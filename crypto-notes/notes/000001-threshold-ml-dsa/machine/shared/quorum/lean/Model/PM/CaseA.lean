import Model.PM.Stmt
/-! What the server keeps true under an oracle function. -/
namespace E2E.PM.Ca
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
open Lighter (CallS AnsS Vq Got Ph PS Pos Played ysLaw plant takeAll Ext)
open Lighter.Layer (hashAll stock)
open Lighter.Layer.Low (Has has_plant plant_look)
attribute [local irreducible] unifT Lighter.Layer.pointsAt Lighter.Layer.select unifP ysLaw
variable {α β : Type} {O : Bytes → Y}

/-- All results under O have P. -/
def All (O : Bytes → Y) (P : α → Prop) : Prog Bytes Y α → Prop
  | .ret x => P x
  | .ask x k => All O P (k (O x))
  | .coin d k => ∀ b, d.Supp b → All O P (k b)
theorem All.le {P : α → Prop} {T : Prog Bytes Y α} (h : All O P T) {f g : α → Rat} (c : ∀ a, P a → f a ≤ g a) : (under O T).E f ≤ (under O T).E g := by
  induction T with
  | ret x => rw [under_ret, under_ret]; exact c x h
  | ask x k ih => rw [under_ask, under_ask]; exact ih _ h
  | coin d k ih => rw [under_coin, under_coin]; exact E_mono_supp fun b hb => ih b (h b hb)
theorem All.bind {P : α → Prop} {Q : β → Prop} {T : Prog Bytes Y α} {f : α → Prog Bytes Y β} (h : All O P T) (c : ∀ a, P a → All O Q (f a)) :
    All O Q (T.bind f) := by
  induction T with
  | ret x => exact c x h
  | ask x k ih => exact ih _ h
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem All.map {P : α → Prop} {Q : β → Prop} {T : Prog Bytes Y α} {f : α → β} (h : All O P T) (c : ∀ a, P a → Q (f a)) : All O Q (T.map f) :=
  All.bind (f := fun a => .ret (f a)) h c
theorem all_fail {P : α → Prop} : All O P Prog.fail := fun b _ => b.elim
theorem all_hash : ∀ l : List Bytes, All O (· = l.map O) (hashAll l)
  | [] => rfl
  | _ :: l => (all_hash l).map fun _ e => by rw [e]; rfl
theorem plant_own {x y} : ∀ (l : List Bytes) (τ : Table Bytes Y), look (plant l (l.map O) τ) x = some y → look τ x = some y ∨ y = O x
  | [], _, h => .inl h
  | z :: l, τ, h => by
    rcases plant_own l _ h with g | g
    · split at g
      · simp only [look] at g
        split at g
        · next e => cases g; exact .inr (by rw [e])
        · exact .inl g
      · exact .inl g
    · exact .inr g
theorem has_ext {τ τ' : Table Bytes Y} (e : Ext τ τ') : ∀ {l ys}, Has τ l ys → Has τ' l ys
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => ⟨e _ _ h.1, has_ext e h.2⟩
theorem lookup_mem {N : Type} {j : Nat × Nat} {n : N} : ∀ {p : Lighter.Pool N}, p.lookup j = some n → ∃ e ∈ p, e.2 = n
  | [], h => nomatch h
  | (a, b) :: p, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self, rfl⟩
    · exact let ⟨e, m, q⟩ := lookup_mem h; ⟨e, List.mem_cons_of_mem _ m, q⟩
theorem take_all {N : Type} {F : N → Prop} : ∀ (l : List (Nat × Nat)) (p : Lighter.Pool N) {r}, takeAll l p = some r → (∀ e ∈ p, F e.2) →
    (∀ g ∈ r.1, F g) ∧ ∀ e ∈ r.2, F e.2
  | [], _, _, h, a => by cases h; exact ⟨nofun, a⟩
  | j :: l, p, _, h, a => by
    obtain ⟨n, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, m, rfl⟩ := lookup_mem h1
    have := take_all l _ h2 fun e m => a e (List.mem_filter.1 m).1
    exact ⟨fun g q => (List.mem_cons.1 q).elim (fun z => z ▸ a e m) (this.1 g), this.2⟩

variable (O) (sb : Lighter.Ball) (M : Mat)
noncomputable def pts (p : Plant) : List Bytes := KL.pointsAt M p.μ p.w p.d
def Fine (g : Got) : Prop := g.o.isSome = true → g.ys.length = 32 ∧ ¬ Twice sb g.ys
structure After (μ : Y) (live : Bool) (τ : Table Bytes Y) (r : Played × List Plant) : Prop where
  ext : Ext τ r.1.tbl
  new : ∀ x y, look r.1.tbl x = some y → look τ x = some y ∨ y = O x ∨ ∃ p ∈ r.2, x ∈ pts M p
  has : ∀ p ∈ r.2, Has r.1.tbl (pts M p) p.ys ∧ ¬ Twice sb p.ys
  one : r.2 = [] ∨ live = true ∧ ∃ p, r.2 = [p] ∧ p.μ = μ
  back : ∀ e ∈ r.1.back, Fine sb e.2
variable {O sb M}
theorem play_all (hA : KL.Apart M) (μ : Y) : ∀ (l : List (Pos × Got)) (live : Bool) (j : Nat) (τ : Table Bytes Y), (∀ x ∈ l, Fine sb x.2) →
    All O (After O sb M μ live τ) (playM srcH sb M μ live j l τ)
  | [], _, _, _, _ => by unfold playM; exact ⟨fun _ _ h => h, fun _ _ h => .inl h, nofun, .inl rfl, nofun⟩
  | (p, g) :: l, live, j, τ, h => by
    unfold playM
    intro d _
    dsimp only
    have hg : Fine sb g := h _ List.mem_cons_self
    have hl := fun x m => h x (List.mem_cons_of_mem _ m)
    have bk : ∀ b : Lighter.Pool Got, (∀ e ∈ b, Fine sb e.2) → ∀ e ∈ (if live = true then b else ((p.1, p.2.1), g) :: b), Fine sb e.2 := fun b a e m => by
      split at m
      · exact a e m
      · exact (List.mem_cons.1 m).elim (fun z => z ▸ hg) (a e)
    have ok : (KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d).Nodup ∧ (KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d).length = 32 := by
      unfold Lighter.Layer.pointsAt; exact Lighter.Layer.Sp.points_ok LF.KL_fit LF.KL_full LF.KL_ok hA ..
    have pe : pts M ⟨μ, fun i => g.w i + p.2.2 i, d, g.ys⟩ = KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d := rfl
    generalize KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d = xs at *
    have up : ∀ ys, Ext τ (plant xs ys τ) := fun ys _ _ z => Lighter.Layer.SimA.plant_some _ _ _ z
    split
    · exact all_fail
    next nw =>
    by_cases acc : (live && g.o.isSome) = true
    · simp only [acc, if_true]
      obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 acc
      have dead : (live && g.o.isNone && (KL.select sb g.ys).isSome) = false := by cases e : g.o <;> simp_all
      intro v _
      rw [dead]
      refine (play_all hA μ l false _ _ hl).map fun r a => ?_
      have e : r.2 = [] := a.one.elim id fun z => nomatch z.1
      refine ⟨fun x y z => a.ext _ _ (up _ _ _ z), fun x y z => ?_, fun q m => ?_, .inr ⟨a1, _, by rw [e], rfl⟩, bk _ a.back⟩
      · rcases a.new x y z with u | u | ⟨q, m, u⟩
        · rcases plant_look x xs g.ys τ with w | w
          · exact .inl (w ▸ u)
          · exact .inr (.inr ⟨_, List.mem_cons_self, pe ▸ w.2⟩)
        · exact .inr (.inl u)
        · exact .inr (.inr ⟨q, List.mem_cons_of_mem _ m, u⟩)
      · rcases List.mem_cons.1 m with rfl | m
        · refine ⟨pe ▸ has_ext a.ext (has_plant _ _ _ (ok.2.trans (hg a2).1.symm) ok.1 fun x hx => ?_), (hg a2).2⟩
          cases w : look τ x with
          | none => rfl
          | some _ => exact absurd (List.any_eq_true.2 ⟨x, hx, by rw [w]; rfl⟩) nw
        · exact a.has q m
    · simp only [acc, Bool.false_eq_true, if_false]
      refine All.bind (P := (· = xs.map O)) (by split <;> exact all_hash xs) fun ys e v _ => (play_all hA μ l _ _ _ hl).map fun r a => ?_
      subst e
      refine ⟨fun x y z => a.ext _ _ (up _ _ _ z), fun x y z => ?_, a.has, a.one.imp id fun z => ⟨?_, z.2⟩, bk _ a.back⟩
      · rcases a.new x y z with u | u
        · exact (plant_own _ _ u).imp id .inl
        · exact .inr u
      · exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 z.1).1).1

def backs : Ph → Lighter.Pool Got | .fixed _ _ b => b | .tested _ b => b | .done => []
variable (O sb M) in
structure Inv (s : SM) (u : List Y) : Prop where
  tbl : ∀ x y, look s.1.low.tbl x = some y → y = O x ∨ ∃ p ∈ s.2, x ∈ pts M p
  has : ∀ p ∈ s.2, Has s.1.low.tbl (pts M p) p.ys ∧ ¬ Twice sb p.ys
  pool : ∀ e ∈ s.1.pool, Fine sb e.2
  phs : ∀ φ ∈ s.1.phases, ∀ e ∈ backs φ, Fine sb e.2
  sub : (s.2.map (·.μ)).Sublist u
def noted (u : List Y) (q : CallS) (a : AnsS) : List Y := match q, a with | .phase μ _, .offsets _ => μ :: u | _, _ => u
theorem rec_len {t D R f xa b} (h : (KL.records sb M t D R f xa fun _ => false).Supp b) {a : Nat} (ha : a < 32) : (rawOf (b a)).ys.length = 32 := by
  obtain ⟨ys, h1, h⟩ := supp_bind h
  obtain ⟨o, -, h⟩ := supp_bind h
  have m := List.mem_range.2 ha
  have x : ysLaw.Supp (ys a) := prodF_supp h1 a m
  have y : (KL.post sb M t R f (xa a) (ys a) (o a)).Supp (b a) := prodF_supp h a m
  unfold ysLaw at x
  rw [← iid_length _ _ x]
  rcases e : o a with ⟨v, _ | ⟨j, Z⟩⟩ <;> rw [e] at y <;> obtain ⟨w, -, q⟩ := supp_map y <;> rw [q] <;> rfl
theorem step_all (hA : KL.Apart M) (ka) (H t) {s : SM} {u : List Y} (h : Inv O sb M s u) (q : CallS) :
    All O (fun r => Inv O sb M r.2 (noted u q r.1)) (srv srcH sb M true ka (KL.simLaws sb M H t) s q) := by
  have set : ∀ (p : Nat) (φ φ' : Ph), s.1.phases[p]? = some φ → (∀ e ∈ backs φ', e ∈ backs φ) → ∀ ψ ∈ s.1.phases.set p φ', ∀ e ∈ backs ψ, Fine sb e.2 :=
    fun p φ φ' a b ψ m e z => (List.mem_or_eq_of_mem_set m).elim (fun m => h.phs ψ m e z) fun c => h.phs φ (List.mem_of_getElem? a) e (b e (c ▸ z))
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [srv]; split
      · exact h
      · next e =>
        have up : Ext s.1.low.tbl ((x, O x) :: s.1.low.tbl) := fun z y a => by
          simp only [look]; split
          · next g => rw [← g, e] at a; cases a
          · exact a
        refine ⟨fun z y a => ?_, fun p m => ⟨has_ext up (h.has p m).1, (h.has p m).2⟩, h.pool, h.phs, h.sub⟩
        simp only [look] at a; split at a
        · next g => cases a; exact .inl (by rw [g])
        · exact h.tbl z y a
    | key => simp only [srv, All]; split <;> exact ⟨h.tbl, h.has, h.pool, h.phs, h.sub⟩
    | convert V =>
      simp only [srv]; split
      · exact fun _ _ => ⟨h.tbl, h.has, h.pool, h.phs, h.sub⟩
      · exact h
    | sample row f xa void =>
      simp only [srv]; split
      · split
        · intro b hb
          dsimp only
          split
          · exact all_fail
          · next n =>
            refine ⟨h.tbl, h.has, fun e m => (List.mem_append.1 m).elim (fun m _ => ?_) (h.pool e), h.phs, h.sub⟩
            obtain ⟨g, m', rfl⟩ := List.mem_map.1 m
            have m := List.fst_mem_of_mem_zipIdx m'
            refine ⟨?_, fun w => n ⟨trivial, _, m, w⟩⟩
            obtain ⟨a, ha, e⟩ := List.mem_map.1 m
            exact e ▸ rec_len hb (List.mem_range.1 ha)
        · exact h
      · exact h
    | _ => exact fun r hr => by rw [supp_pure hr]; exact h
  | phase μ l =>
    simp only [srv]; split
    · next gs pool e =>
      split
      · have k := take_all _ _ e h.pool
        refine (play_all hA μ _ true 0 _ fun x m => k.1 _ (List.of_mem_zip m).2).map fun r a =>
          ⟨fun x y z => ?_, fun p m => ?_, k.2, fun φ m => ?_, ?_⟩
        · rcases a.new x y z with w | w | ⟨p, m, w⟩
          · exact (h.tbl x y w).imp id fun ⟨p, m, w⟩ => ⟨p, List.mem_append_right _ m, w⟩
          · exact .inl w
          · exact .inr ⟨p, List.mem_append_left _ m, w⟩
        · exact (List.mem_append.1 m).elim (a.has p) fun m => ⟨has_ext a.ext (h.has p m).1, (h.has p m).2⟩
        · refine (List.mem_append.1 m).elim (h.phs φ) fun m => ?_
          rw [List.mem_singleton.1 m]; split
          · exact a.back
          · exact nofun
        · show ((r.2 ++ s.2).map (·.μ)).Sublist (μ :: u)
          rcases a.one with w | ⟨-, p, w, rfl⟩ <;> rw [w]
          · exact h.sub.cons _
          · exact h.sub.cons_cons _
      · exact h
    · exact h
  | test p =>
    intro r hr
    rw [supp_pure hr]; split
    · next e => exact ⟨h.tbl, h.has, h.pool, set _ _ _ e fun _ m => m, h.sub⟩
    · exact h
  | release p =>
    intro r hr
    rw [supp_pure hr]; split
    · next e => exact ⟨h.tbl, h.has, fun x m => (List.mem_append.1 m).elim (h.phs _ (List.mem_of_getElem? e) x) (h.pool x), set _ _ _ e nofun, h.sub⟩
    · exact h

end E2E.PM.Ca
