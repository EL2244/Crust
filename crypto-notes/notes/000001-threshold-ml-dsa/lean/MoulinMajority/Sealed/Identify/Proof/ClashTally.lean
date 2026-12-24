import MoulinMajority.Sealed.Identify.Proof.Plan
/-! # The log of sums and tags grows no faster than the steps -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Each call that c marks adds w to the credit k, and the result meets P at the credit that the path has reached. -/
def Tally (c : Q → Bool) (w : ℕ) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, k, P => P a k
  | .draw _ f, k, P => ∀ b, Tally c w (f b) k P
  | .ask x f, k, P => ∀ r, Tally c w (f r) (k + (c x).toNat * w) P
variable {c : Q → Bool} {c' : Q' → Bool} {w k : ℕ} {P P' : α → ℕ → Prop} {T : β → ℕ → Prop}
theorem Tally.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Tally c w p k P) (h' : ∀ a k, P a k → Tally c w (f a) k T) : Tally c w (p >>= f) k T := by
  show Tally c w (p.bind f) _ _
  induction p generalizing k with
  | ret a => exact h' a k h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem Tally.mono {p : Prog Q R α} (h : Tally c w p k P) (u : ∀ a k, P a k → P' a k) : Tally c w p k P' := by
  induction p generalizing k with
  | ret a => exact u a k h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem Tally.grows (p : Prog Q R α) (k : ℕ) : Tally c w p k fun _ k' => k ≤ k' := by
  induction p generalizing k with
  | ret a => exact le_rfl
  | draw q g ih => exact fun b => ih b k
  | ask x g ih => exact fun r => (ih r _).mono fun _ _ u => (Nat.le_add_right ..).trans u
theorem Tally.serve {p : Prog Q R α} {r : (x : Q) → σ → Prog Q' R' (R x × σ)} (up : ∀ a k k', P a k → k ≤ k' → P a k')
    (u : ∀ x s k, Tally c' w (r x s) k fun _ k' => k + (c x).toNat * w ≤ k') {k'} (h : Tally c w p k P) (l : k ≤ k') (s) :
    Tally c' w (p.serve r s) k' fun y => P y.1 := by
  induction p generalizing k k' s with
  | ret a => exact up a _ _ h l
  | draw q g ih => exact fun b => ih b (h b) l s
  | ask x g ih => exact Tally.bind (p := r x s) (u x s k') fun y k'' e => ih y.1 (h y.1) (by omega) y.2

variable {G : Setup} {V : Type} {D : Form G V}
def sends : Threshold.Move (layered D) ⊕ Held G × Seen G V → Bool := Sum.elim (!·.isOracle) fun _ => false
/-- With the credit a in hand, the code ends with the credit b in hand. -/
structure Owes (p : Coordinator D α) (a b : ℕ) : Prop where
  out : ∀ h k e, h.read.length + a + e ≤ k → Tally sends G.n (p h) k fun r k' => r.2.read.length + b + e ≤ k'
variable {a b d : ℕ}
theorem Owes.bind {p : Coordinator D α} {f : α → Coordinator D β} (h : Owes p a b) (h' : ∀ x, Owes (f x) b d) : Owes (p >>= f) a d :=
  ⟨fun s k e l => Tally.bind (p := p s) (h.out s k e l) fun r k' u => (h' r.1).out r.2 k' e u⟩
theorem Owes.lift {p : Coordinator D α} (h : Owes p a b) (d : ℕ) : Owes p (a + d) (b + d) :=
  ⟨fun s k e l => (h.out s k (d + e) (by omega)).mono fun _ _ u => by omega⟩
theorem Owes.weak {p : Coordinator D α} (h : Owes p a b) {a' b'} (l : a ≤ a') (l' : b' ≤ b) : Owes p a' b' :=
  ⟨fun s k e u => (h.out s k e (by omega)).mono fun _ _ u => by omega⟩
theorem Owes.free {p : Coordinator D α} (h : Owes p 0 0) (d : ℕ) : Owes p d d := by simpa using h.lift d
theorem Owes.ret (x : α) : Owes (pure x : Coordinator D α) a 0 := ⟨fun _ _ _ l => show _ ≤ _ by dsimp only; omega⟩
theorem Owes.map {p : Coordinator D α} (f : α → β) (h : Owes p a b) : Owes (f <$> p) a b :=
  ⟨fun s k e l => Tally.bind (p := p s) (h.out s k e l) fun _ _ u => u⟩
theorem Owes.keeps {p : Prog _ _ α} : Owes (fun s => (·, s) <$> p : Coordinator D α) 0 0 :=
  ⟨fun s k e l => Tally.bind (Tally.grows p k) fun _ _ u => show _ ≤ _ by dsimp only; omega⟩
theorem Owes.ite {u : Prop} {_ : Decidable u} {p q : Coordinator D α} (h : Owes p a b) (h' : Owes q a b) : Owes (if u then p else q) a b := by
  split_ifs; exacts [h, h']
theorem owes_ask (v : Seen G V) : Owes (askCorrupt (D := D) v) 0 0 :=
  ⟨fun s k e l => Tally.bind (Tally.grows _ k) fun _ _ u => show _ ≤ _ by dsimp only; omega⟩
theorem owes_point (x : Point G) : Owes (point (D := D) x) 0 0 := .keeps
theorem owes_expand (u rid salt j k) : Owes (expand (D := D) u rid salt j k) 0 0 := by
  unfold expand; first | exact owes_point _ | exact (owes_point _).map _
theorem owes_oracles (p : X α) : Owes (oracles (D := D) p) 0 0 := .keeps
theorem owes_drawn (p : PMF α) : Owes (drawn (D := D) p) 0 0 := .keeps
theorem owes_tell (j x) : Owes (tell (D := D) j x) 0 G.n := .map _ ⟨fun s k e l r => show _ ≤ k + 1 * G.n by dsimp only; omega⟩
theorem owes_modify {f : Held G → Held G} (h : ∀ s, (f s).read.length ≤ s.read.length + a) : Owes (modify f : Coordinator D _) a 0 :=
  ⟨fun s k e l => show (f s).read.length + 0 + e ≤ k by have := h s; omega⟩
theorem owes_sum {n : ℕ} {f : Fin n → Coordinator D α} {g : Fin n → ℕ} (h : ∀ j, Owes (f j) 0 (g j)) : Owes (each n f) 0 (∑ j, g j) := by
  induction n with
  | zero => exact .ret _
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine (h 0).bind fun _ => Owes.bind (b := ∑ j : Fin n, g j.succ + g 0) (by simpa using (ih fun j => h j.succ).lift (g 0)) fun _ => ?_
    simpa [Nat.add_comm] using (Owes.ret (a := 0) (D := D) _).lift (g 0 + ∑ j : Fin n, g j.succ)
theorem owes_each {n : ℕ} {f : Fin n → Coordinator D α} (h : ∀ j, Owes (f j) 0 0) : Owes (each n f) 0 0 := by simpa using owes_sum (g := fun _ => 0) h
theorem owes_mapM {f : γ → Coordinator D α} (h : ∀ x, Owes (f x) 0 0) (l : List γ) : Owes (l.mapM f) 0 0 := by
  induction l with
  | nil => exact .ret _
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => .ret _
theorem owes_filterMapM {f : γ → Coordinator D (Option α)} (h : ∀ x, Owes (f x) 0 0) (l : List γ) : Owes (l.filterMapM f) 0 0 := by
  induction l with
  | nil => exact .ret _
  | cons x l ih =>
    rw [List.filterMapM_cons]
    refine (h x).bind fun y => ?_
    cases y
    exacts [ih, ih.bind fun _ => .ret _]
theorem owes_elim {o : Option γ} {p : Coordinator D α} {f : γ → Coordinator D α} (h : Owes p a b) (h' : ∀ x, Owes (f x) a b) : Owes (o.elim p f) a b := by
  cases o; exacts [h, h' _]
def credit (s : Finset (Party G)) : ℕ := #(s \ G.corrupt) * G.n
/-- The credit for the honest parties of s that spoke. -/
def earned (s : Finset (Party G)) (w : Party G → Word G) : ℕ := #{j ∈ s \ G.corrupt | w j ≠ .nothing} * G.n
/-- The code earns a credit that depends on its result. -/
structure Earns (p : Coordinator D α) (f : α → ℕ) : Prop where
  out : ∀ h k e, h.read.length + e ≤ k → Tally sends G.n (p h) k fun r k' => r.2.read.length + f r.1 + e ≤ k'
theorem Earns.bind {p : Coordinator D α} {g : α → ℕ} {f : α → Coordinator D β} (h : Earns p g) (h' : ∀ x, Owes (f x) (g x) d) : Owes (p >>= f) 0 d :=
  ⟨fun s k e l => Tally.bind (p := p s) (h.out s k e (by omega)) fun r k' u => (h' r.1).out r.2 k' e u⟩
theorem earns_each {n : ℕ} {f : Fin n → Coordinator D α} {g : Fin n → α → ℕ} (h : ∀ j, Earns (f j) (g j)) : Earns (each n f) fun y => ∑ j, g j (y j) := by
  induction n with
  | zero => exact ⟨fun _ _ _ l => show _ ≤ _ by simpa using l⟩
  | succ n ih =>
    exact ⟨fun s k e l => Tally.bind (p := f 0 s) ((h 0).out s k e l) fun r k' u => Tally.bind (p := each n (fun j => f j.succ) r.2)
      ((ih fun j => h j.succ).out r.2 k' (g 0 r.1 + e) (by omega)) fun r' k'' u' => show _ ≤ _ by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega⟩
theorem earns_gather (s v opens x) : Earns (gather (D := D) s v opens x) (earned s) := by
  refine ⟨fun h k e l => Tally.bind (p := askCorrupt v h) ((owes_ask v).out h k e (by omega)) fun r k u => ?_⟩
  have := earns_each (D := D) (f := fun j => if j ∈ (s \ G.corrupt) \ r.1.mute then tell j (x j) else pure .nothing)
    (g := fun j y => if j ∈ s \ G.corrupt ∧ y ≠ .nothing then G.n else 0) fun j => ⟨fun h k e l => by
      by_cases m : j ∈ (s \ G.corrupt) \ r.1.mute
      · rw [if_pos m]; exact ((owes_tell j _).out h k e (by omega)).mono fun _ _ u => by split_ifs <;> omega
      · rw [if_neg m]; show _ ≤ _; simpa using l⟩
  refine Tally.bind (this.out r.2 k e (by omega)) fun (y : (Party G → Word G) × Held G) k u => Tally.bind (p := askCorrupt _ y.2)
    ((owes_ask _).out y.2 k _ (le_of_eq_of_le (Nat.add_assoc ..).symm u)) fun a k u => le_trans ?_ u
  rw [← sum_filter, sum_const, smul_eq_mul, add_zero, ← add_assoc]
  refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card fun j m => ?_)) _) _
  obtain ⟨m, q⟩ := mem_filter.1 m
  refine mem_filter.2 ⟨mem_univ _, m, fun z => q ?_⟩
  dsimp only; rw [if_neg (mem_sdiff.1 m).2]; split_ifs
  exacts [rfl, z]
theorem owes_give (s opens c x) : Earns (give (D := D) s opens c x) (earned s) := earns_gather ..
theorem owes_gather (s v opens x) : Owes (gather (D := D) s v opens x) 0 0 :=
  ⟨fun h k e l => ((earns_gather ..).out h k e (by omega)).mono fun _ _ u => by omega⟩
theorem owes_give' (s opens c x) : Owes (give (D := D) s opens c x) 0 0 := owes_gather ..
theorem all_spoke {s S : Finset (Party G)} {w due} (h : ¬ (sorted s S w due).Nonempty) : credit s ≤ earned s w := by
  refine Nat.mul_le_mul_right _ (card_le_card fun j m => mem_filter.2 ⟨m, fun (z : w j = _) => h (.inr (.inr (.inl (List.ne_nil_of_mem (a := j) ?_))))⟩)
  exact List.mem_filter.2 ⟨(mem_sort _).2 (mem_sdiff.1 m).1, by rw [z]⟩
theorem logged_le (s : Finset (Party G)) (f : Party G → Read G) (g : Party G → Party G → Read G) :
    ((honest s).flatMap fun i => f i :: (others s i).map (g · i)).length ≤ credit s := by
  rw [List.length_flatMap, credit, ← length_sort (s := s \ G.corrupt) (· ≤ ·)]
  refine List.sum_le_card_nsmul _ G.n (fun y m => ?_) |>.trans (by simp [honest])
  obtain ⟨i, mi, rfl⟩ := List.mem_map.1 m
  have : i ∈ s := (mem_sdiff.1 ((mem_sort _).1 mi)).1
  have e := card_erase_add_one this
  have := card_le_univ s
  simp only [List.length_cons, List.length_map, others, length_sort, Fintype.card_fin] at *
  omega
theorem owes_unwrapped (l v s S last c w) : Owes (unwrapped (D := D) l v s S last c w) (earned s w) 0 := by
  unfold unwrapped; dsimp only
  split_ifs with z
  · exact .ret _
  refine Owes.bind (b := 0) (owes_modify fun h => ?_) fun _ => ?_
  · rw [List.length_append, Nat.add_comm]; exact Nat.add_le_add_left ((logged_le s _ fun j i => .tag l v j i (markIn s w j i)).trans (all_spoke z)) _
  refine (owes_each fun i => by split_ifs; exacts [(owes_point _).map _, .ret _]).bind fun m =>
    (owes_each fun i => by split_ifs; exacts [owes_filterMapM (fun _ => (owes_point _).map _) _, .ret _]).bind fun _ => ?_
  split_ifs
  exacts [.ret _, .ret _, (owes_give' ..).bind fun _ => .ret _]
variable (dec : Reader G) (t : Task G) (h : Record G)
theorem owes_opened (s last c w) : Owes (h.opened (D := D) dec t s last c w) (earned s w) 0 := by
  unfold Record.opened
  refine (owes_unwrapped ..).bind fun y => ?_
  split
  swap; · exact .ret _
  dsimp only; split_ifs
  · exact .ret _
  exact .map _ (owes_each fun j => (owes_each fun k => owes_elim (.ret _) fun _ => (owes_expand ..).map _).bind fun _ => .ret _)
theorem owes_wrap (s m v) : Owes (h.wrap (D := D) s m v) 0 0 :=
  (owes_each fun j => by split_ifs; exacts [owes_point _, .ret _]).bind fun _ => (owes_point _).bind fun _ => .ret _
theorem owes_disclose (c) : Owes (h.disclose (D := D) t c) 0 0 := by
  unfold Record.disclose
  refine (owes_give ..).bind fun _ => (owes_unwrapped ..).bind fun y => ?_
  split
  swap; · exact .ret _
  dsimp only; split_ifs
  · exact .ret _
  refine (owes_each fun i => ?_).bind fun _ => ?_
  · split_ifs
    exacts [(owes_mapM (fun _ => by exact owes_point _) _).bind fun _ => (owes_mapM (fun _ => by exact owes_point _) _).bind fun _ => .ret _, .ret _]
  split_ifs
  · exact .ret _
  refine (owes_modify fun _ => by exact le_rfl).bind fun _ => (owes_each fun i => ?_).bind fun _ => .ret _
  split_ifs
  swap; · exact .ret _
  exact (owes_each fun j => by split_ifs; exacts [(owes_point _).bind fun _ => (owes_point _).bind fun _ => .ret _, .ret _]).bind fun _ =>
    (owes_each fun k => by split_ifs; exacts [owes_expand .., .ret _]).bind fun _ => .ret _
theorem owes_unbound (audited m) : Owes (h.unbound (D := D) t audited m) 0 0 :=
  (owes_each fun i => by
    split_ifs
    exacts [owes_each fun k => by split_ifs; exacts [owes_elim (.ret _) fun _ => (owes_point _).map _, .ret _], .ret _]).bind fun _ => .ret _
theorem owes_salted (x : Shot G) : Owes (salted (D := D) x) 0 0 :=
  Owes.bind (b := 0) ⟨fun _ _ _ l => l⟩ fun _ => (owes_ask _).bind fun _ => (owes_modify fun _ => by exact le_rfl).bind fun _ => .ret _
theorem owes_early (key c) (p : PreCommit G (PrepResult G)) : ∀ h x, Owes (early (D := D) dec t key c p h x) 0 0 := by
  induction p with
  | done κ => exact fun _ _ => .ret _
  | fail => exact fun h _ => (owes_disclose t h c).map _
  | ask z => exact z.elim
  | send s k ih =>
    intro h x
    rw [early]
    extract_lets j₁
    have u₁ (y) : Owes (j₁ y) 0 0 := by
      rcases y with y | ⟨h', m⟩
      · exact .ret _
      simp -zeta only [j₁]
      extract_lets b j₂
      have u₂ (r) : Owes (j₂ r) 0 0 := by
        simp -zeta only [j₂]
        extract_lets v v' j₃
        have u₃ (names) : Owes (j₃ names) 0 0 :=
          .ite (.ret _) ((owes_wrap ..).bind fun y => .ite ((owes_disclose ..).map _) (ih _ _ _ _))
        exact .ite ((owes_unbound ..).bind u₃) ((Owes.ret _).bind u₃)
      refine .ite (((owes_oracles _).map _).bind u₂) (.ite ((Owes.ret _).bind u₂) ?_)
      clear_value j₂
      split
      exacts [(Owes.ret _).bind u₂, (owes_drawn _).bind u₂, ((owes_oracles _).map _).bind u₂, (Owes.ret _).bind u₂]
    refine (owes_give ..).bind fun w => .ite (Owes.bind (b := 0) (.weak (a := 0) ?_ (Nat.zero_le _) le_rfl) u₁) (((owes_opened ..).map _).bind u₁)
    cases Record.dealt t h w
    exacts [.ret _, (owes_salted _).map _]
theorem owes_late (i c phase) (p : PostCommit G β) : ∀ h x opens due, Owes (late (D := D) dec t i c phase p h x opens due) 0 0 := by
  induction p with
  | done b => exact fun _ _ _ _ => (owes_give' ..).bind fun _ => .ret _
  | fail => exact fun _ _ _ _ => (owes_give' ..).bind fun _ => .ret _
  | ask z k ih => exact fun _ _ _ _ => (owes_oracles _).bind fun _ => ih _ _ _ _ _
  | send s k ih =>
    intro h x opens due
    rw [late]
    refine (owes_give ..).bind fun w => ?_
    dsimp only
    split_ifs
    all_goals
      refine Owes.bind (b := 0) (by first | exact owes_opened .. | exact .ret _) fun y => ?_
      split
      swap; · exact .ret _
      repeat' first
        | exact .ret _ | exact ih _ _ _ _ _ _ | exact owes_elim (owes_wrap ..) fun _ => .ret _
        | refine Owes.bind (b := 0) ?_ fun _ => ?_ | split
theorem owes_phases (pub i c) (n : ℕ) : ∀ p signed, Owes (phases (D := D) dec t pub i c h n p signed) 0 0 := by
  induction n with
  | zero => exact fun _ _ => .ret _
  | succ n ih =>
    intro p signed
    rw [phases]
    repeat' first
      | exact .ret _ | exact ih _ _ | exact owes_ask _ | exact owes_late .. | refine Owes.bind (b := 0) ?_ fun _ => ?_ | split
theorem owes_batch (pub S i key K n) : Owes (batch (D := D) dec pub S i key K n) 0 0 := by
  unfold batch
  repeat' first
    | exact .ret _ | exact owes_ask _ | exact owes_late .. | exact owes_early .. | exact owes_phases .. | exact owes_point _
    | exact owes_modify fun _ => by exact le_rfl | exact owes_gather ..
    | refine Owes.bind (b := 0) ?_ fun _ => ?_ | split | dsimp only
theorem owes_lifetime (pub key K) (n : ℕ) : ∀ p, Owes (lifetime (D := D) dec pub key K n p) 0 0 := by
  induction n with
  | zero => exact fun _ => .ret _
  | succ n ih =>
    intro p
    rw [lifetime]
    repeat' first
      | exact .ret _ | exact ih _ | exact owes_ask _ | exact owes_batch .. | refine Owes.bind (b := 0) ?_ fun _ => ?_ | split | dsimp only
theorem Tally.via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (up : ∀ a k k', P a k → k ≤ k' → P a k')
    (u : ∀ x k, Tally c' w (r x) k fun _ k' => k + (c x).toNat * w ≤ k') {k'} (h : Tally c w p k P) (l : k ≤ k') : Tally c' w (p.via r) k' P := by
  induction p generalizing k k' with
  | ret a => exact up a _ _ h l
  | draw q g ih => exact fun b => ih b (h b) l
  | ask x g ih => exact Tally.bind (p := r x) (u x k') fun y k'' e => ih y (h y) (by omega)
/-- The log has at most one entry for each machine and step. -/
theorem tally_joined (B : Cheaters D) (n : ℕ) (z) : Tally (!·.isOracle) G.n (B.joined dec n z) 0 fun y k => y.2.length ≤ k := by
  refine Tally.bind (Tally.via (P := fun (r : _ × Held G) k => r.2.read.length ≤ k) (c := Sum.elim (!·.isOracle) fun _ => false) (fun _ _ _ u l => u.trans l)
    (fun x k => ?_) ?_ le_rfl) fun _ _ u => u
  · rcases x with x | x
    exacts [fun _ => le_rfl, fun _ => by simp [Tally]]
  refine Tally.bind (Tally.serve (P := fun (r : _ × Held G) k => r.2.read.length ≤ k) (c := sends) (fun _ _ _ u l => u.trans l) (fun x s k => ?_)
    ((((owes_ask _).bind fun _ => (owes_lifetime dec ..).bind fun _ => .ret _).out {} 0 0 le_rfl).mono fun _ _ u => u) le_rfl _) fun _ _ u => u
  rcases x with x | x
  · exact fun _ => le_rfl
  · exact (Tally.grows _ k).mono fun _ _ u => by simpa [sends] using u
end MoulinMajority.Sealed.Identify
