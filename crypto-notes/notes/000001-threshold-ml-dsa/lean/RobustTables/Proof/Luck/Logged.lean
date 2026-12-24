import RobustTables.Proof.Luck.RarePlan
import RobustTables.Proof.Luck.Flat
import Common.OracleGames.Proof.CountLaw

/-! # The record of the coordinator and the table

Each order for an oracle, each run of (Z1) and each account of an honest party on a dispute calls its cell, and the table keeps it. -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
namespace Record

section General
variable {Q α β σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : σ → Prop}
/-- Each run of the code ends in a state that meets the test. -/
def Hits (h : (x : Q) → σ → PMF (R x × σ)) (Ψ : σ → Prop) (c : Prog Q R α) : Prop := ∀ s, ∀ r ∈ (lawWith h c s).support, Ψ r.2
theorem Hits.right {c : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Hits h Ψ (f a)) : Hits h Ψ (c >>= f) := fun _ _ hr =>
  let ⟨_, _, hx⟩ := mem_lawWith_seq.1 hr; hf _ _ _ hx
theorem Hits.left (hk : ∀ x s, Ψ s → ∀ r ∈ (h x s).support, Ψ r.2) {c : Prog Q R α} (hc : Hits h Ψ c) (f : α → Prog Q R β) :
    Hits h Ψ (c >>= f) := fun _ _ hr => let ⟨_, hy, hx⟩ := mem_lawWith_seq.1 hr; lawWith_inv hk _ (hc _ _ hy) _ hx
theorem Hits.map {c : Prog Q R α} (hc : Hits h Ψ c) (f : α → β) : Hits h Ψ (f <$> c) := fun _ _ hr => by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr; exact hc _ _ hx
theorem Hits.each (hk : ∀ x s, Ψ s → ∀ r ∈ (h x s).support, Ψ r.2) {n : ℕ} {f : Fin n → Prog Q R α} (i : Fin n) (hi : Hits h Ψ (f i)) :
    Hits h Ψ (each n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [each_succ]
    refine Fin.cases (fun hi => hi.left hk _) (fun i hi => Hits.right fun _ => (ih (f := fun i => f i.succ) i hi).left hk _) i hi
/-- The count of calls holds for the rest of a run. -/
theorem calls_rest {o : Q → Bool} {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (hc : Law.Calls o (c >>= f) n) {s : σ} :
    ∀ r ∈ (lawWith h c s).support, Law.Calls o (f r.1) n := by
  induction c generalizing n s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact hc
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hc b hb) r hr
  | ask x k ih =>
    intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact Law.calls_mono (ih y.1 (hc.2 y.1) r hr) (Nat.sub_le _ _)
end General

/-- The cell is fixed or in the table. -/
def Got {Z : Type} {V : Z → Type} (P : Z → Prop) (z : Z) (T : Tab V) : Prop := P z ∨ T z ≠ none
theorem Got.grown {Z : Type} {V : Z → Type} {P : Z → Prop} {z : Z} {T T' : Tab V} (h : Got P z T) (g : Grown T T') : Got P z T' :=
  h.imp id fun h => by obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 h; rw [g z v e]; simp
theorem hits_ask {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : Z → Prop} {g : (z : Z) → V z} (z : Z) (k : V z → Prog Z V α) :
    Hits (mixed ν P g) (Got P z) (.ask z k) := fun T r hr => by
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  refine Got.grown ?_ (grown_mixed hr)
  rcases mem_mixed hy with ⟨a, -⟩ | ⟨-, a, -⟩
  · exact .inl a
  · exact .inr (by rw [a]; simp)

variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {ν : (z : Cell X) → PMF z.Val} {P : Cell X → Prop} {g : X.Fixed}
  {α β : Type}
variable (C C' Q key ν P g) in
/-- The law of a move on this table. -/
abbrev mv := onMove C C' Q key (mixed ν P g)
theorem grown_run {A : X.Player α} {u r} (hr : r ∈ (lawWith (mv C C' Q key ν P g) A u).support) : Grown u.2 r.2.2 :=
  grown_mixed (r := ((r.1, r.2.1), r.2.2)) ((mem_onMove C C' Q key _).1 hr)
theorem grown_move {x u r} (hr : r ∈ (mv C C' Q key ν P g x u).support) : Grown u.2 r.2.2 := by
  rw [← lawWith_call (mv C C' Q key ν P g)] at hr; exact grown_run hr
theorem got_move {z : Cell X} : ∀ x u, Got P z u.2 → ∀ r ∈ (mv C C' Q key ν P g x u).support, Got P z r.2.2 :=
  fun _ _ h _ hr => h.grown (grown_move hr)
theorem hits_play {z : Cell X} {x : X.Move} (h : ∀ F W V, Hits (mixed ν P g) (Got P z) (move C C' Q key x (F, W, V))) :
    Hits (mv C C' Q key ν P g) (fun u => Got P z u.2) (play x) := fun u r hr => by
  rw [play, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h u.1.1 u.1.2.1 u.1.2.2 _ _ hy
theorem hits_late (z : X.Late) : Hits (mv C C' Q key ν P g) (fun u => Got P (aft z) u.2) (play (.late (.ask z))) :=
  hits_play fun _ _ _ => hits_ask (aft z) _
theorem hits_early (z : X.Early) : Hits (mv C C' Q key ν P g) (fun u => Got P (fore z) u.2) (play (.ask z)) :=
  hits_play fun _ _ _ => hits_ask (fore z) _
theorem lift_bind {Q Z : Type} {A : Q → Type} {V : Z → Type} (c : Prog Q A α) (f : α → Prog Q A β) :
    lift (V := V) (c >>= f) = lift c >>= fun a => lift (f a) := via_bind ..
theorem hits_row (j : p.Party) (d : X.Dispute) (mine ψ) :
    Hits (mv C C' Q key ν P g) (fun u => Got P (aft (.weights d)) u.2) (play (.late (.judge j (.row d mine ψ)))) :=
  hits_play fun F W V => by
    refine Hits.map ?_ _
    simp only [step, Aft.holds, map_eq_pure_bind]
    rw [LawfulMonad.bind_assoc, lift_bind]
    exact Hits.right fun _ => hits_ask (aft (.weights d)) _

/-! ## The calls of the cheaters -/
variable (P) in
/-- The table holds the calls in the record. -/
def Holds (a : X.Asked) (T : Tabs X) : Prop := ∀ z v, ¬ P (fore z) → a z = some v → T (fore z) = some v
variable (C C' Q key ν P g) in
/-- The code keeps this, from the record `a` to the record `out` of its result. -/
def Tr (a : X.Asked) (A : X.Player α) (out : α → X.Asked) : Prop :=
  ∀ u, Holds P a u.2 → ∀ r ∈ (lawWith (mv C C' Q key ν P g) A u).support, Holds P (out r.1) r.2.2
theorem Tr.any (a : X.Asked) (A : X.Player α) : Tr C C' Q key ν P g a A fun _ => a :=
  fun _ h _ hr z v n e => grown_run hr _ _ (h z v n e)
theorem Tr.bind {a : X.Asked} {A : X.Player α} {out : α → X.Asked} {f : α → X.Player β} {out' : β → X.Asked}
    (h : Tr C C' Q key ν P g a A out) (hf : ∀ x, Tr C C' Q key ν P g (out x) (f x) out') : Tr C C' Q key ν P g a (A >>= f) out' :=
  fun _ i _ hr => let ⟨_, hy, hx⟩ := mem_lawWith_seq.1 hr; hf _ _ (h _ i _ hy) _ hx
theorem Tr.map {a : X.Asked} {A : X.Player α} {f : α → β} {out : β → X.Asked} (h : Tr C C' Q key ν P g a A fun x => out (f x)) :
    Tr C C' Q key ν P g a (f <$> A) out := fun _ i _ hr => by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr; exact h _ i _ hx
theorem Tr.pure {a : X.Asked} {x : α} {out : α → X.Asked} (e : out x = a) : Tr C C' Q key ν P g a (pure x) out := fun _ i _ hr => by
  rw [mem_lawWith_pure.1 hr, e]; exact i
theorem Tr.foldlM {γ : Type} {out : α → X.Asked} {f : α → γ → X.Player α} (hf : ∀ s y, Tr C C' Q key ν P g (out s) (f s y) out) (l : List γ) (s : α) :
    Tr C C' Q key ν P g (out s) (l.foldlM f s) out := by
  induction l generalizing s with
  | nil => exact Tr.pure rfl
  | cons y l ih => rw [List.foldlM_cons]; exact (hf s y).bind ih
theorem tr_early (a : X.Asked) (z : X.Early) : Tr C C' Q key ν P g a (play (.ask z)) fun y => update a z (some y) := fun u i r hr z' v n e => by
  by_cases c : z' = z
  · subst c
    simp only [update_self] at e
    rw [play, lawWith_call] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨w, hw, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain rfl := mem_lawWith_pure.1 hy
    rcases mem_mixed hw with ⟨b, -⟩ | ⟨-, b, -⟩
    · exact absurd b n
    · exact b.trans e
  · simp only [update_of_ne c] at e; exact grown_run hr _ _ (i z' v n e)
theorem tr_peep (M : Set Item) (x : Bytes ⊕ X.Peep) (a : X.Asked) : Tr C C' Q key ν P g a (peep M x a) Prod.snd := by
  rcases x with z | x
  · exact Tr.map (Tr.any _ _)
  · cases x with
    | early z => exact Tr.map (tr_early a z)
    | late z => cases z <;> exact Tr.map (Tr.any _ _)
    | _ => exact Tr.map (Tr.any _ _)
variable {Z : X.Cheats}
theorem tr_tell (w : X.Word) (N : X.Net Z.σ) : Tr C C' Q key ν P g N.asked (tell Z w N) fun r => r.2.asked :=
  Tr.map fun _ i r hr => lawWith_serve_inv (Inv := fun a u => Holds P a u.2) (fun x a u i => tr_peep N.fixed x a u i) _ i r hr
theorem tr_aloud (x : Call p) (N : X.Net Z.σ) : Tr C C' Q key ν P g N.asked (aloud Z x N) fun r => r.2.asked :=
  (Tr.any _ _).bind fun _ => (tr_tell _ _).bind fun _ => Tr.pure rfl
theorem tr_naming (y : Option Item) (N : X.Net Z.σ) : Tr C C' Q key ν P g N.asked (naming Z y N) fun r => r.2.asked :=
  (tr_tell _ _).bind fun _ => (Tr.any _ _).bind fun _ => Tr.pure rfl
theorem tr_making (y : Item) (N : X.Net Z.σ) : Tr C C' Q key ν P g N.asked (making Z y N) fun r => r.asked := by
  cases y with
  | coin n => exact Tr.map (tr_aloud _ _)
  | _ => exact (tr_tell _ _).bind fun _ => Tr.map (tr_aloud _ _)
theorem tr_network (x : Bytes ⊕ X.Order) (N : X.Net Z.σ) : Tr C C' Q key ν P g N.asked (network C Z x N) fun r => r.2.asked := by
  rcases x with z | x
  · exact Tr.map (Tr.any _ _)
  · cases x with
    | key => exact (tr_aloud _ _).bind fun _ => (tr_naming _ _).bind fun _ => Tr.pure rfl
    | make b =>
      exact Tr.foldlM (out := fun r : (Name → X.R.Slot) × X.Net Z.σ => r.2.asked)
        (fun s y => (tr_making _ _).bind fun _ => (tr_naming _ _).bind fun _ => Tr.pure rfl) _ (fun _ => default, N)
    | settle b K =>
      refine (tr_tell _ _).bind fun r => ?_
      dsimp only
      split
      · exact (Tr.any _ _).bind fun _ => Tr.pure rfl
      · exact Tr.pure rfl
    | round S r =>
      refine (Tr.any _ _).bind fun _ => (tr_tell _ _).bind fun y => ?_
      cases r <;> exact Tr.pure rfl
    | notice S x => exact (Tr.any _ _).bind fun _ => tr_tell _ _
    | account S c => exact (Tr.any _ _).bind fun _ => (tr_tell _ _).bind fun _ => Tr.map (Tr.any _ _)
    | pair => exact (Tr.any _ _).bind fun _ => (tr_tell _ _).bind fun _ => Tr.pure rfl
    | _ => exact Tr.map (Tr.any _ _)

/-! ## The record -/
theorem read_grown {L : X.Log} {T T' : Tabs X} (h : Read C P L T) (gr : Grown T T') : Read C P L T' :=
  ⟨fun z m => Got.grown (h.late z m) gr, fun z m => Got.grown (h.early z m) gr, fun x s M m => Got.grown (h.check x s M m) gr,
    fun S c m j hj d mine ψ e => Got.grown (h.row S c m j hj d mine ψ e) gr⟩
theorem hits_account (S : Finset p.Party) (c : p.Party → X.Fore ⊕ X.Aft) (N : X.Net Z.σ) {j : p.Party} (hj : j ∈ S \ C) {d mine ψ}
    (e : c j = .inr (.row d mine ψ)) : Hits (mv C C' Q key ν P g) (fun u => Got P (aft (.weights d)) u.2) (network C Z (.inr (.account S c)) N) := by
  refine Hits.left got_move (Hits.each got_move j ?_) _
  rw [if_pos hj, e]
  exact (hits_row j d mine ψ).map _
theorem keeps_noting (x : X.Deed) (s : X.Net Z.σ × X.Log) (u : X.State × Tabs X) (i : Read C P s.2 u.2 ∧ Holds P s.1.asked u.2) :
    ∀ r ∈ (lawWith (mv C C' Q key ν P g) (noting C Z x s) u).support, Read C P r.1.2.2 r.2.2 ∧ Holds P r.1.2.1.asked r.2.2 := by
  obtain ⟨N, L⟩ := s
  intro r hr
  have old := read_grown i.1 (grown_run hr)
  rcases x with x | x
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    refine ⟨⟨fun z m => ?_, fun z m => ?_, fun x s M m => ?_, fun S c m j hj d mine ψ e => ?_⟩, tr_network x N u i.2 y hy⟩
    · rcases List.mem_cons.1 m with e | m
      · obtain rfl := Sum.inl.inj e; exact (hits_late z).map _ u y hy
      · exact old.late z m
    · rcases List.mem_cons.1 m with e | m
      · obtain rfl := Sum.inl.inj e; exact (hits_early z).map _ u y hy
      · exact old.early z m
    · rcases List.mem_cons.1 m with e | m
      · cases e
      · exact old.check x s M m
    · rcases List.mem_cons.1 m with e' | m
      · obtain rfl := Sum.inl.inj e'; exact hits_account S c N hj e u y hy
      · exact old.row S c m j hj d mine ψ e
  · obtain ⟨t, -, ht⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 ht
    refine ⟨⟨fun z m => old.late z (by simpa using m), fun z m => old.early z (by simpa using m), fun x' s M m => ?_,
      fun S c m => old.row S c (by simpa using m)⟩, Tr.any _ _ u i.2 y hy⟩
    rcases List.mem_cons.1 m with e | m
    · cases e; exact hits_late (.lanes x.v x.i t) u y hy
    · exact old.check x' s M m
/-- Each counted entry stands for one counted call. -/
theorem count_le (c : X.Office' α) (s : X.Net Z.σ × X.Log) (u : X.State × Tabs X) {k : ℕ} (hc : Law.Calls tries (c.serve (noting C Z) s) k) :
    ∀ r ∈ (lawWith (mv C C' Q key ν P g) (c.serve (noting C Z) s) u).support, r.1.2.2.countP Counted ≤ s.2.countP Counted + k := by
  induction c generalizing s u k with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact Nat.le_add_right _ _
  | draw l f ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b s u (hc b hb) r hr
  | ask x f ih =>
    obtain ⟨N, L⟩ := s
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have one (e : y.1.2.2.countP Counted ≤ L.countP Counted + 1) (k1 : 1 ≤ k) (hk : Law.Calls tries ((f y.1.1).serve (noting C Z) y.1.2) (k - 1)) :
        r.1.2.2.countP Counted ≤ L.countP Counted + k := by have := ih _ _ _ hk r hr; omega
    rcases x with x | x
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      by_cases hx : Counted (X := X) (.inl x) = true
      · have e : (Sum.inl x :: L).countP Counted ≤ L.countP Counted + 1 := by rw [List.countP_cons]; split <;> omega
        rcases x with z | x
        · cases hx
        · cases x with
          | late z => obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hw; exact one e hc.1 (hc.2 v.1)
          | early z => obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hw; exact one e hc.1 (hc.2 v.1)
          | _ => cases hx
      · have := ih _ _ _ (calls_rest hc _ hy) r hr
        simpa only [List.countP_cons, if_neg hx, Nat.add_zero] using this
    · obtain ⟨t, ht, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hy
      exact one (by rw [List.countP_cons]; split <;> omega) (hc t ht).1 ((hc t ht).2 v.1)
end Record
open Record

theorem logged : Logged := fun p X C C' Z Q key next n h h' m ν P g hc r hr => by
  rw [played_eq] at hr
  have hr' : (r.1.1, r.1.2, r.2) ∈ (lawWith (mv C C' Q key ν P g) (noted C Z Q next n) (({}, {}, {}), fun _ => none)).support :=
    (mem_onMove C C' Q key _).2 hr
  have a := lawWith_serve_inv (Inv := fun (s : X.Net Z.σ × X.Log) (u : X.State × Tabs X) => Read C P s.2 u.2 ∧ Record.Holds P s.1.asked u.2)
    (fun x s u i => keeps_noting x s u i) (coordinator' X Q next n) (s := ({ own := Z.start }, [])) (t := (({}, {}, {}), fun _ => none))
    ⟨⟨by simp, by simp, by simp, by simp⟩, fun _ _ _ e => by cases e⟩ _ hr'
  exact ⟨a.1, by simpa using count_le _ _ _ (calls_tries hc) _ hr', a.2⟩

end RobustTables.Luck
