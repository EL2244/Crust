import Moulin.Counted.Box
import Moulin.Counted.TightSwap
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Counted.Proof.Coordinator.LawHome
import MoulinMajority.Counted.Proof.Programs.LawCount
import MoulinMajority.Counted.Proof.Programs.LawPiece
import MoulinMajority.Proof.Combined.Count
import MoulinMajority.Proof.Combined.Union
import MoulinMajority.Proof.LinkMachCount
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common.Hop Cost MoulinMajority.Counted.Programs.Mask MoulinMajority.Linking.Count
noncomputable section
namespace MoulinMajority.Counted.Cheaters.Probe
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Mask MoulinMajority.Counted.Cheaters.Home Cost.Tight MoulinMajority.ByteMove MoulinMajority.ByteMove.YKept MoulinMajority.OnBytes
open MoulinMajority.Linking.Mch (only_bind only_serve only_via only_true)
open Quantum (Same)
open Common (Layer Nothing Sends onBelow)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {α β γ σ Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {k : Kit G}

theorem leaves_outer {P : β → Prop} {p : Prog Q R β} (u : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret => exact u
  | draw l f ih => exact fun b => ih b (u b) s
  | ask x f ih => exact Mask.leaves_bind (leaves_any _) fun r _ => ih r.1 (u r.1) r.2
theorem leaves_inner {ok : Q → Prop} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (u : ∀ x s, ok x → I s → Leaves (fun r => I r.2) (h x s)) {p : Prog Q R β} (o : Linking.Mch.Only ok p) {s} (i : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret => exact i
  | draw l f ih => exact fun b => ih b (o b) i
  | ask x f ih => exact Mask.leaves_bind (u x s o.1 i) fun r e => ih r.1 (o.2 r.1) e
theorem leaves_right {Z₀ : Type} {V₀ : Z₀ → Type} {P : β → Prop} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Leaves P p) :
    Leaves P (right (V₀ := V₀) p) := by
  induction p with
  | ret => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => cases x <;> exact fun b => ih b (h b)
section
variable {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → PMF (R x × σ)} {φ : γ × σ → ℝ≥0∞}
theorem mean_leaves {P : β → Prop} {f f' : β → Prog (Q ⊕ Z) (Two R V) γ} (e : ∀ a, P a → ∀ T s, mean' ν h φ (f a) T s = mean' ν h φ (f' a) T s)
    {p : Prog (Q ⊕ Z) (Two R V) β} (u : Leaves P p) : ∀ T s, mean' ν h φ (p.bind f) T s = mean' ν h φ (p.bind f') T s := by
  induction p with
  | ret a => exact e a u
  | draw l g ih => exact fun T s => (mean_draw' ..).trans ((congrArg _ (funext fun b => ih b (u b) T s)).trans (mean_draw' ..).symm)
  | ask x g ih =>
    intro T s
    rcases x with x | z
    · rw [Prog.bind, Prog.bind, mean_below', mean_below']; exact congrArg _ (funext fun r => ih r.1 (u _) T r.2)
    rw [Prog.bind, Prog.bind]
    cases e' : T z with
    | some b => rw [mean_old' e', mean_old' e']; exact ih b (u _) T s
    | none => rw [mean_new' e', mean_new' e']; exact congrArg _ (funext fun b => ih b (u _) _ s)
theorem mean_sure {c : γ} {p : Prog (Q ⊕ Z) (Two R V) γ} (o : Linking.Mch.Only (·.isRight) p) (u : Leaves (· = c) p) : ∀ T s, mean' ν h φ p T s = φ (c, s) := by
  induction p with
  | ret a => exact fun T s => (mean_ret' a).trans (by rw [show a = c from u])
  | draw l g ih => exact fun T s => (mean_draw' ..).trans ((congrArg _ (funext fun b => ih b (o b) (u b) T s)).trans (avg_const' ..))
  | ask x g ih =>
    intro T s
    rcases x with x | z
    · exact absurd o.1 (by simp)
    cases e' : T z with
    | some b => rw [mean_old' e']; exact ih b (o.2 _) (u _) T s
    | none => rw [mean_new' e']; exact (congrArg _ (funext fun b => ih b (o.2 _) (u _) _ s)).trans (avg_const' ..)
end

def Neat (w : Wires G) (l : List (Party G × KeyInfo)) : Prop := Matches w l ∧ (l.map (·.1)).Nodup ∧ ∀ y ∈ l, y.1 ∈ G.members y.2.committee
abbrev neatLast (o : α) (s : Wires G) : Count.Last G (α × Bool) :=
  .ask (.inl .look) fun y => if Neat s y.2 then (o, ·) <$> probe s else pure (o, true)
def neatV (r : α × Wires G) : Prog (Vault G) Vault.Reply (α × Bool) :=
  .ask .look fun y => if Neat r.2 y.2 then (r.1, ·) <$> probeV r.2 else pure (r.1, true)
theorem neat_run (B : ByteAdversary G α) : (Count.wireOf k neatLast).run B = fun pk => wired' k B pk >>= neatV := by
  funext pk
  refine Eq.trans (congrArg (aside _) ?_) (Linking.Mch.aside_via _ _)
  rw [Hop.via_bind, wired', Hop.via_serve]
  refine congrArg (Prog.bind _) (funext fun (r : α × Wires G) => congrArg (Prog.ask _) (funext fun y => ?_))
  change _ = Prog.via _ (if Neat r.2 y.2 then _ else _)
  split_ifs
  · rw [probe_via]; exact (Hop.via_map ..).symm
  · rfl
abbrev steps (last : α → State G → X Bool) := (vault false (Party G → Bytes) (α × Bool)).comp (core fun o s => (o.2 || ·) <$> last o.1 s)
variable {last last' : α → State G → X Bool}
theorem steps_keep (x) (s : (steps last).σ) (i : Housed s.2) : Leaves (fun r => Housed r.2.2) ((steps last).host x s) :=
  Home.leaves_map (leaves_inner (ok := fun _ => True) (I := Housed) (fun y z _ i => by
    rcases y with (y | y) | y
    exacts [leaves_right (Mask.leaves_via (bare_keeps y z i) _), fun _ => i, y.elim]) (only_true _) i)
theorem swap_eq {I : α → Prop} (e : ∀ o s, I o → last o s = last' o s) {D : (Party G → Bytes) → Prog (Vault G) Vault.Reply (α × Bool)}
    (h : ∀ pk, Leaves (fun r => I r.1) (D pk)) : (steps last).run D = (steps last').run D := funext fun pk => by
  have same : (steps last').host = (steps last).host := congrArg (Law.nest _) (funext fun y => by cases y <;> rfl)
  change aside _ (Prog.bind ((D pk).serve _ _) _) = aside _ (Prog.bind ((D pk).serve (steps last').host _) _)
  rw [same]
  exact congrArg (aside _) (bind_leaves (p := (D pk).serve (steps last).host ((), .init)) (f := fun r => (steps last).last r.1 r.2)
    (g := fun r => (steps last').last r.1 r.2) (leaves_outer (h pk) _ _) fun r i =>
    congrArg (fun p : X Bool => right (((r.1.2 || ·) <$> p).via fun y => .ask (.inr y) .ret)) (e r.1.1 r.2.2.2 i))
theorem served_side {I' α' I'' α'' Q'' Z' : Type} {R'' : Q'' → Type} {V' : Z' → Type} (L : Layer I' R α' I'' R'' α'') (s : L.σ) (p : Prog Z V β) :
    (right (V₀ := V') (p.via (R' := Two R V) fun y => .ask (.inr y) .ret)).serve (L.inner _) s =
      (·, s) <$> p.via fun y => .ask (.inr (.inl (.inr y))) .ret := by
  induction p with
  | ret => rfl
  | draw l f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem probe_same (off : ∀ o s, ¬ (s.stored.map (·.1)).Nodup → Leaves (· = true) (last o s)) (B : ByteAdversary G α) (i) :
    Same ((safe k false).run ((probedOf k last).run B) i) ((safe k false).run ((steps last).run ((Count.wireOf k neatLast).run B)) i) := by
  rw [probed_run, neat_run, ← tools.composes, ← tools.composes]
  refine same_of_mean fun τ h φ t => ?_
  let K := (steps last).comp (safe k false)
  have keep (x) (s : K.σ) (i : Housed s.1.2) : Leaves (fun r => Housed r.2.1.2) (K.host x s) :=
    Home.leaves_map (leaves_outer (steps_keep x s.1 i) _ _)
  change mean' _ h φ (Prog.bind (Prog.serve K.host (Prog.bind _ _) _) _) _ _ = mean' _ h φ (Prog.bind (Prog.serve K.host (Prog.bind _ _) _) _) _ _
  rw [serve_bind', serve_bind', bind_bind, bind_bind]
  refine mean_leaves (fun r i T s => ?_)
    (leaves_inner (ok := fun _ => True) (I := fun s : K.σ => Housed s.1.2) (fun x s _ => keep x s) (only_true _) housed_init) _ _
  obtain ⟨⟨o, w⟩, z⟩ := r
  let l := z.1.2.2.stored.map fun y => (y.1, y.2.1)
  change mean' _ h φ (Prog.bind (Prog.serve K.host ((fun b => (o, b || decide (¬ Matches w l))) <$> probeV w) z) _) _ _ =
    mean' _ h φ (Prog.bind (Prog.serve K.host (if Neat w l then (o, ·) <$> probeV w else pure (o, true)) z) _) _ _
  split_ifs with c
  · simp only [c.1, not_true, decide_false, Bool.or_false]
  have ends (b) (z' : K.σ) : Linking.Mch.Only (·.isRight) (K.last (o, b) z') ∧
      (b = true ∨ Leaves (· = true) (last o z'.1.2.2) → Leaves (· = true) (K.last (o, b) z')) := by
    change Linking.Mch.Only _ (Prog.bind (Prog.serve _ (right _) _) _) ∧ (_ → Leaves _ (Prog.bind (Prog.serve _ (right _) _) _))
    erw [served_side]
    refine ⟨only_bind (only_bind (only_via (fun _ _ => by exact ⟨rfl, fun _ => trivial⟩) (only_true _)) fun _ => trivial) fun _ => trivial,
      fun u => Mask.leaves_bind (P := fun r => r.1 = true) (Home.leaves_map (Mask.leaves_via (Home.leaves_map ?_) _)) fun _ => id⟩
    rcases u with rfl | u
    exacts [leaves_all' (fun _ => rfl) _, leaves_mono u fun _ e => by simp [e]]
  have echo (x) (s : K.σ) (e : Echo x) : Linking.Mch.Only (·.isRight) (K.host x s) ∧ Leaves (fun r => r.2.1 = s.1) (K.host x s) := by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | ⟨x, f⟩ <;> try exact e.elim
    cases x <;> try exact e.elim
    all_goals exact ⟨⟨rfl, fun _ => trivial⟩, fun _ => rfl⟩
  have same : Leaves (fun r => r.2.1 = z.1) ((probeV w).serve K.host z) :=
    leaves_inner (I := fun s : K.σ => s.1 = z.1) (fun x s e i => leaves_mono (echo x s e).2 fun _ u => u.trans i) (probe_only w) rfl
  have u (b) (z' : K.σ) (e : z'.1 = z.1) : (b || decide (¬ Matches w l)) = true ∨ Leaves (· = true) (last o z'.1.2.2) := by
    by_cases m : Matches w l
    · refine .inr (e ▸ off o _ fun n => c ⟨m, by simpa [l, Function.comp_def] using n, fun y v => ?_⟩)
      obtain ⟨x, v', rfl⟩ := List.mem_map.1 v
      exact i.2.1 x v'
    · simp [m]
  refine (mean_sure ?_ ?_ T s).trans (mean_sure (ends _ z).1 ((ends _ z).2 (.inl rfl)) T s).symm
  all_goals erw [serve_bind', bind_bind]
  · exact only_bind (only_serve (fun x s e => (echo x s e).1) (probe_only w) z) fun r => (ends _ _).1
  · exact Mask.leaves_bind same fun r e => (ends _ _).2 (u _ _ e)

section
open MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.Linking.Count MoulinMajority.ByteMove.YCount
open Common.Hop (calls_le)
theorem own_lin {I I' α' : Type} (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (Inv : L.σ → Prop) (ρ : L.σ → ℕ) (w : ℕ)
    (host : ∀ x s, o x = false → Inv s → Law.Spends c (L.host x s) w fun y _ => Inv y.2 ∧ ρ y.2 ≤ ρ s + 1)
    (last : ∀ a s, Inv s → Law.Calls c (L.last a s) (256 * ρ s + 1)) (first : ∀ i, Law.Spends c (L.first i) 0 fun y _ => Inv y.2 ∧ ρ y.2 = 0)
    (A : I → Prog Q R α) (M : ℕ) (hM : Sends o A M) : L.Own o c A (w * M + 256 * M + 1) := by
  have mine (p : Prog Q R α) : ∀ m s n, Law.Calls (!o ·) p m → Inv s → w * m + 256 * (ρ s + m) + 1 ≤ n → L.Mine o c p s n := by
    induction p with
    | ret a => exact fun m s n _ i l => Law.calls_mono (last a s i) (by omega)
    | draw q f ih => exact fun m s n h i l b hb => ih b m s n (h b hb) i l
    | ask x f ih =>
      intro m s n h i l
      unfold Layer.Mine
      split_ifs with hx
      · intro r; exact ih r m s n (by simpa [hx] using h.2 r) i l
      · have hx' : o x = false := by simpa using hx
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by simpa [hx'] using h.1)
        rw [Nat.mul_succ] at l
        exact Pass.spends_up (host x s hx' i) (by omega) fun r m' m'' ⟨i', le⟩ e =>
          ih r.1 m r.2 m'' (by simpa [hx'] using h.2 r.1) i' (by omega)
  exact fun i => Pass.spends_up (first i) (Nat.zero_le _) fun y m m' ⟨iy, ry⟩ e => mine (A y.1) M y.2 m' (hM y.1) iy (by omega)
theorem filter_product {A B : Type} (p : A × B → Bool) (l' : List B) {n : ℕ} : ∀ {l : List A},
    (∀ x ∈ l, (l'.filter fun y => p (x, y)).length ≤ n) → ((l ×ˢ l').filter p).length ≤ n * l.length
  | [], _ => by simp
  | x :: l, h => by
    have := filter_product p l' fun y m => h y (List.mem_cons_of_mem _ m)
    have := h x List.mem_cons_self
    rw [List.product_cons, List.filter_append, List.length_append, List.filter_map, List.length_map, List.length_cons, Nat.mul_succ]
    simp only [Function.comp_def]; omega
theorem card_on (h : G.Ok) (ρ : ℕ) : #(G.members ρ) ≤ 128 :=
  (card_le_card_of_injOn G.point (t := Icc 1 128) (fun j _ => by simpa using h.1 j) (h.2 ρ).1.injOn).trans (by simp)
theorem mates_le (ok : G.Ok) {w : Wires G} {l} (h : Neat w l) :
    ((w.stored ×ˢ w.stored).filter fun p => decide (SameKey p.1 p.2)).length ≤ 128 * w.stored.length := by
  obtain ⟨⟨rfl, m⟩, n, on⟩ := h
  refine filter_product _ _ fun x hx => ?_
  have n' : ((w.stored.filter fun y => decide (SameKey x y)).map (·.1)).Nodup :=
    (by simpa [Function.comp_def] using n : (w.stored.map (·.1)).Nodup).sublist (List.filter_sublist.map _)
  rw [← List.length_map (·.1), ← List.toFinset_card_of_nodup n']
  refine (card_le_card fun j hj => ?_).trans (card_on ok x.2.2.1.committee)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
  obtain ⟨hy, e⟩ := List.mem_filter.1 hy
  rw [(m x hx y hy).1.1 (of_decide_eq_true e).2.2.2]
  exact on _ (List.mem_map_of_mem hy)
theorem neat_spends (ok : G.Ok) (o : α) (w : Wires G) :
    WSpends (Sum.elim Count.weight fun _ => 0) (neatLast o w) (256 * w.stored.length + 1) fun _ _ => True := by
  refine ⟨Nat.le_add_left 1 _, fun y => ?_⟩
  dsimp only
  split_ifs with c
  swap; · trivial
  unfold probe fresh
  refine wspends_map'.2 fun b _ => wspends_map'.2 (wspends_up (wspends_mapM (n := 2) (fun p => ?_) _) ?_)
  · exact ⟨by simp [Count.weight], fun τ => ⟨by simp [Count.weight], fun r => trivial⟩⟩
  · have := mates_le ok c
    simp only [Sum.elim_inl, Count.weight]; omega
theorem neat_sends (hk : k.Ok) {A : ByteAdversary G α} {M : ℕ} (hM : Sends isOra A M) :
    Sends Low.isOra ((vault false (Party G → Bytes) (α × Bool)).run ((Count.wireOf k neatLast).run A)) (2 ^ 29 * (2 * M + 2 + 2)) := by
  have own := own_lin ((Count.wireOf k (neatLast (α := α))).comp (vault false (Party G → Bytes) _)) isOra (onBelow (!Low.isOra ·))
    (fun s => Count.Inv s.1) (fun s => s.1.stored.length) (2 ^ 29) (fun x s hx i => ?_) (fun a s _ => ?_) (fun pk => by exact Count.start pk) A M hM
  · have P : (Count.wireOf k (neatLast (α := α))).Profile isOra Vault.isOra (2 * ·) := wire_profile k α
    have p := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ P).2.2 _ _ _ _ _ _ _ (vault_profile (G := G) false (Party G → Bytes) (α × Bool))
    rw [← tools.composes]
    exact sends_more ((tools.passes _ _ _ _ _ _ _ _ _ _ _ _ p).2.1 A _ own) (by omega)
  · refine Law.spends_map.2 (spends_serve_inner (vault false _ _) _ Count.weight
      (fun y t => Law.calls_map.2 (calls_via_inl _ _ _ (vault_calls false y)))
      (P := fun a : x.Reply × Wires G => Count.Inv a.2 ∧ a.2.stored.length ≤ s.1.stored.length + 1) s.2
      (wspends_ends (wspends_via Count.weight ((answer_costs hk.1 x (by simp [hx]) s.1 i).weigh Count.weight 1 1 (2 ^ 16)
        (fun v o => ?_) (fun v _ e => ?_) (fun v l e h => ?_) (by norm_num))) (ends_via _ (answer_recs k x hx s.1))))
    · cases v <;> first | exact le_rfl | cases o
    · cases v <;> first | exact le_rfl | cases e
    · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
      cases v <;> cases e <;> simp only [Count.weight] <;> omega
  · have h := spends_serve_inner (vault (G := G) false (Party G → Bytes) (α × Bool)) (!Low.isOra ·) Count.weight
      (fun y t => Law.calls_map.2 (calls_via_inl _ _ _ (vault_calls false y))) (P := fun _ => True) s.2 (neat_spends hk.1 a s.1)
    exact calls_le (m := 0) (Law.calls_iff.2 h) (fun _ => trivial) (by omega)
end
end MoulinMajority.Counted.Cheaters.Probe
