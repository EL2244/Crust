import Ogive.Proof.Pairs.KeepOpenMid
/-! # Open at a party of B -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow Inner)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ} {σ : State slots Γ}
  {t t' : Shadow (.pairs slots) Γ} {i : Γ.Party} {pid ct : Hash} {P : Pool slots Γ} {b K : ℕ} {cm : Fin 4 → Hash} {sum : Fin 64 → Γ.ρ.Wrap}
/-- What the step of an Open gives: the answer of the game, and a frame. -/
def OpenStep (a : Rho × Mat) (s rest : Pair) (g : Table slots Γ) (v : Vals slots Γ) (ℓ : Trace slots Γ) (σ : State slots Γ) (t : Shadow (.pairs slots) Γ)
    (i : Γ.Party) (pid : Hash) (b K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap)
    (r : (Option (Salt × (Fin 4 → Salt)) × Keeper slots Γ) × Shadow (.pairs slots) Γ) (ℓ' : Trace slots Γ) : Prop :=
  Clean ℓ' g v ∧ Tabled g ℓ' r.2 ∧ r.1 = eval g (Ogive.open i (σ.keepers i) pid b K cm sum) ∧
  (r.1.1 = none ∧ Frame a s rest g v ℓ ℓ' σ { σ with keepers := update σ.keepers i r.1.2 } t r.2 ∨
    r.1.1.isSome ∧ ∃ ct P, (σ.keepers i).pools pid = some P ∧ r.1.2 = (σ.keepers i).setBlock (pid, b) (some (.opened K cm sum ct)) ∧
      ∀ y : Pairs.Links, (∀ z, P.more.string = some z → y.string = some z) → Frame a s rest g v ℓ ℓ' σ (afterOpen σ i pid b K cm sum ct P y) t r.2)
theorem frame_clear {l : List (Ora slots Γ)} :
    Frame a s rest g v ℓ (l.map .pub ++ ℓ) σ { σ with keepers := update σ.keepers i ((σ.keepers i).setBlock (pid, b) none) } t (grown g t l) :=
  Frame.keeper (List.subset_append_right _ _) (Acts.one (m := .clear (pid, b)) trivial trivial) new_pub rfl rfl rfl rfl
theorem Tabled.opened (h : Tabled g ℓ t) (l : List (Ora slots Γ)) : Tabled g (l.map .pub ++ ℓ) (grown g t l) :=
  h.grow (l := l) (fun _ => rfl) fun z => by simp
theorem Tabled.still (h : Tabled g ℓ t) (e : t'.table = t.table) (m : ∀ z, .pub z ∈ ℓ' ↔ .pub z ∈ ℓ) : Tabled g ℓ' t' := fun z => by rw [e, h z]; simp only [m]
/-- The state before the Open is marked. -/
structure Opening (a : Rho × Mat) (s : Pair) (g : Table slots Γ) (v : Vals slots Γ) (ℓ ℓ' : Trace slots Γ) (t t' : Shadow (.pairs slots) Γ)
    (i : Γ.Party) (pid ct : Hash) (P : Pool slots Γ) (b K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Prop where
  (table : Tabled g ℓ' t') (sent : t'.sent = t.sent) (opens : t'.opens = (i, ct) :: t.opens) (ready : t.ready ⊆ t'.ready)
  (kinds : ∀ x ∈ ℓ', x ∈ ℓ ∨ Silent x ∨ (∃ z, x = .pub z) ∨ x = .mark (.seat pid P.S) ∨ (P.S (partner P.p), ct) ∈ t.opens ∧
    (x = .unlock (comsOf pid P.S b K) ∧ (Content g ℓ' pid P.S b K cm sum ct → ∀ ℓ'', ℓ' ⊆ ℓ'' → Both ℓ'' pid P.S b K ct → Done g v ℓ'' t' pid P.S b K) ∨
      ∃ j < K, ∃ w, x = .mark (.summed pid (b + j) w)))
  (count : t'.tosses = t.tosses ∨ t'.tosses = t.tosses + K ∧ ∀ j < K, ∃ w, Has ℓ' (.summed pid (b + j) w))
  (unlock : (P.S (partner P.p), ct) ∈ t.opens → .unlock (comsOf pid P.S b K) ∈ ℓ')
theorem mem_comsOf {S : Seats slots Γ} {p} (h : groupOf p = hidden Γ) : .com pid S p b K ∈ comsOf pid S b K := by
  rcases eq_inB.1 h with rfl | rfl <;> simp
theorem open_tail (hv : Solves g v) (h : Due a s rest g v ℓ ℓ' σ t i pid ct P b K cm sum) (m : Opening a s g v ℓ ℓ' t t' i pid ct P b K cm sum)
    (exact : sum = below K sum) (name : ct = g (onH (.content pid P.S b K cm sum))) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) ((do
      mark (.opens i (P.S (partner P.p)) pid b K ct)
      let own ← op (.get (.gate i (P.S (partner P.p)) ct))
      pure ((← op (.look (.salted pid b K i (P.S (partner P.p)) ct)), fun p => if p = partner P.p then own else 0),
        (σ.keepers i).setBlock (pid, b) (some (.opened K cm sum ct))) : Code slots Γ ((Salt × (Fin 4 → Salt)) × Keeper slots Γ)) t') ℓ'
      fun r => OpenStep a s rest g v ℓ σ t i pid b K cm sum ((some r.1.1, r.1.2), r.2) := by
  have old {x} (u : x ∈ ℓ') (n : ¬ Silent x) (n₁ : ∀ z, x ≠ .pub z) (n₂ : ∀ S, x ≠ .mark (.seat pid S)) (n₃ : ∀ L, x ≠ .unlock L)
      (n₄ : ∀ j w, x ≠ .mark (.summed pid j w)) : x ∈ ℓ := by
    rcases m.kinds x u with u | u | ⟨_, u⟩ | u | ⟨-, ⟨u, -⟩ | ⟨_, -, _, u⟩⟩
    exacts [u, (n u).elim, (n₁ _ u).elim, (n₂ _ u).elim, (n₃ _ u).elim, (n₄ _ _ u).elim]
  have oldO {j l p c d e} (u : Has ℓ' (.opens j l p c d e)) : Has ℓ (.opens j l p c d e) := old u id nofun nofun nofun nofun
  have oldM {p S q c d} (u : .make (.com p S q c d) ∈ ℓ') : .make (.com p S q c d) ∈ ℓ := old u id nofun nofun nofun nofun
  have mateB : InB (P.S (partner P.p)) := (seated_inB h.seated).2 ((group_partner _).trans h.group)
  have done {p c d} (u : Has ℓ' (.opens (P.S (partner P.p)) i p c d ct)) := m.unlock (h.inv.blocks.opens _ _ _ _ _ _ (oldO u)).2.1
  refine tri_codeBind.2 (tri_mark.2 ⟨⟨⟨fun _ _ u => h.unopened (oldO u), fun _ _ _ _ u => ?_⟩,
    h.clean.guarded.opens (fun S p e u _ _ _ o => ?_) h.ne fun pid' S p b' K' e u o => ?_⟩, fun _ => ?_⟩)
  · obtain ⟨rfl, rfl, rfl, -⟩ := h.same (oldO u); exact h.unopened (oldO u)
  · obtain rfl := h.set (oldM u.1)
    obtain rfl := seated_injective h.seated (e.trans h.sits.symm)
    exact u.2 _ (done o) (mem_comsOf h.group)
  · obtain ⟨rfl, rfl, rfl, -⟩ := h.same (oldO o)
    obtain rfl := h.set (oldM u.1)
    obtain rfl := seated_injective h.seated e
    exact u.2 _ (done o) (mem_comsOf ((group_partner _).trans h.group))
  refine tri_codeBind.2 (tri_op.2 ⟨⟨trivial, ⟨h.inB, mateB⟩, pid, b, K, .head _⟩, fun _ => tri_codeBind.2 (tri_op.2 ⟨⟨trivial, fun x u => ?_, .tail _ (.head _)⟩,
    fun c => ?_⟩)⟩)
  · simp only [Look.reads, List.mem_cons, List.not_mem_nil, or_false] at u
    rcases u with rfl | rfl
    · exact ⟨h.inB, .tail _ (.tail _ (h.sub (h.sits ▸ (h.inv.blocks.made _ _ _ _ _ h.sent.1).1.2.2)))⟩
    · exact ⟨mateB, h.inB⟩
  have sub : ℓ' ⊆ .look (.salted pid b K i (P.S (partner P.p)) ct) :: .get (.gate i (P.S (partner P.p)) ct) ::
    .mark (.opens i (P.S (partner P.p)) pid b K ct) :: ℓ' := fun _ u => .tail _ (.tail _ (.tail _ u))
  refine ⟨c, m.table.still rfl fun z => by simp, ?_, .inr ⟨rfl, ct, P, h.pool, rfl, fun y string => ?_⟩⟩
  · rw [eval_open g i _ pid h.pool ⟨h.block, exact, h.own.trans (by rw [hv.keeps.com pid P.S (hv _), h.sits])⟩]
    simp only [partners_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true, contentOf, gateOf, answers, hv.keeps.salted, hv.keeps.gate]
    rw [show g (.inr (.inl (.content pid P.S b K cm sum))) = ct from name.symm]
    refine Prod.ext (congrArg some (Prod.ext rfl (funext fun p => ?_))) rfl
    dsimp only; split_ifs with e
    · rw [e]
    · rfl
  have has : Has (_ :: _ :: _ :: ℓ') (.opens i (P.S (partner P.p)) pid b K ct) := List.Mem.tail
    (.look (.salted pid b K i (P.S (partner P.p)) ct)) (.tail (.get (.gate i (P.S (partner P.p)) ct)) (.head ℓ'))
  have both (u : (P.S (partner P.p), ct) ∈ t.opens) : Both (_ :: _ :: _ :: ℓ') pid P.S b K ct := fun e => by
    rcases inB_cases h.group e with e | e <;> rw [e]
    · rw [h.sits]; exact has
    · rw [partner_partner, h.sits]; exact sub (h.sub (h.mate u).1)
  refine frame_open h.pool h.block string (List.Subset.trans h.sub sub) (h.content.mono sub) (fun _ => ⟨_, has⟩) (fun x u => ?_) m.sent
    (m.opens ▸ List.subset_cons_self _ _) (fun j e u => ?_) m.ready (m.count.imp_right fun ⟨e, u⟩ => ?_)
  · rcases List.mem_cons.1 u with rfl | u
    · exact .inr trivial
    rcases List.mem_cons.1 u with rfl | u
    · exact .inr trivial
    rcases List.mem_cons.1 u with rfl | u
    · exact .inr ⟨left_after (h.inv.pools.sound i) h.pool h.block y, m.opens ▸ .head _, Finset.subset_union_right, P.S, P.p, cm, sum, h.sits, rfl,
        h.content.mono sub, h.own, h.sent.mono (List.Subset.trans h.sub sub) (by rw [m.sent])⟩
    rcases m.kinds x u with u₁ | u₁ | ⟨_, rfl⟩ | rfl | ⟨o, ⟨rfl, u₁⟩ | ⟨j, l, w, rfl⟩⟩
    · exact .inl u₁
    · exact .inr u₁.witness
    · exact .inr trivial
    · exact .inr (h.content.mono sub).1
    · refine .inr fun _ _ _ _ _ e => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e <;> cases e <;> exact u₁ h.content _ sub (both o)
    · exact .inr ⟨P.S, b, K, ct, (h.content.mono sub).1, both o, by omega, by omega⟩
  · rw [m.opens] at u
    rcases List.mem_cons.1 u with u | u
    · cases u; exact .inr ⟨_, _, _, _, has⟩
    · exact .inl u
  · obtain ⟨D, e', k, o⟩ := h.count
    refine ⟨D, e.trans e', k, fun x z => (o x z).elim (fun ⟨w, z⟩ => ⟨w, sub (h.sub z)⟩) ?_⟩
    rintro ⟨j, l, rfl⟩
    exact (u j l).imp fun _ z => sub z
theorem openB_tri (hv : Solves g v) (c : Clean ℓ g v) (inv : Inv a s rest g v ℓ σ t) (table : Tabled g ℓ t) (inB : InB i)
    (cap : (σ.attempts ∪ Pairs.block pid b K).card ≤ Γ.Qa) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (openB a.2 i pid (σ.keepers i) b K cm sum t) ℓ (OpenStep a s rest g v ℓ σ t i pid b K cm sum) := by
  have refuse (n : ∀ P, (σ.keepers i).pools pid = some P → ¬ Opens g i (σ.keepers i) pid P b K cm sum) :
      OpenStep a s rest g v ℓ σ t i pid b K cm sum ((none, (σ.keepers i).setBlock (pid, b) none), t) ℓ :=
    ⟨c, table, (eval_open_none g i _ pid n).symm, .inl ⟨rfl, by simpa using frame_clear (l := [])⟩⟩
  refine tri_orElse.2 (tri_need.2 ⟨fun n => refuse fun P e => by simp [n] at e, fun P pool => ?_⟩)
  obtain ⟨pooled, sits, -, -⟩ := inv.pools.pool i pid P pool
  have sent (e : (σ.keepers i).blocks (pid, b) = some (.committed K)) : (t.sent (i, pid, b)).map (·.1) = some (v (.com pid P.S P.p b K)).1 := by
    obtain ⟨_, -, u⟩ := (inv.blocks.committed i pid b K P inB e pool).2.1
    rw [← sits, u]; rfl
  refine tri_liftBind.2 (tri_get.2 (tri_test.2 ⟨fun n => refuse fun P' e o => ?_, fun ⟨block, exact, own⟩ => tri_lift.2 ?_⟩))
  · obtain rfl := Option.some.inj (pool.symm.trans e)
    exact n ⟨o.1, o.2.1, by rw [sent o.1, o.2.2, hv.keeps.com pid P.S (hv _), sits]⟩
  replace own := Option.some.inj (own.trans (sent block))
  refine tri_codeBind.2 (tri_codeBind.2 (tri_check.2 ⟨lawful_of_check ⟨sits, sits ▸ seated_inB pooled.1⟩, fun _ => tri_mark.2 ⟨⟨⟨pooled.1, fun S' u => ?_⟩, trivial⟩,
    fun c₁ => tri_codeBind.2 (safe_run (noDraw_H _) c₁ (fun _ u => by rw [List.mem_singleton.1 u]; trivial) fun c₂ => ?_)⟩⟩))
  · exact (inv.pools.seat pid S' (by simpa using u)).unique c pooled
  generalize e : (asked g (H (.content pid P.S b K cm sum) : Pairs.Code slots Γ _)).map Op.pub ++ _ = ℓ₂ at c₂ ⊢
  replace e : ℓ₂ = .pub (onH (.content pid P.S b K cm sum)) :: .mark (.seat pid P.S) :: .check (P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ)) :: ℓ := e.symm
  have sub : ℓ ⊆ ℓ₂ := e ▸ fun _ u => .tail _ (.tail _ (.tail _ u))
  have h : Due a s rest g v ℓ ℓ₂ σ t i pid (g (onH (.content pid P.S b K cm sum))) P b K cm sum :=
    ⟨inv, inB, pool, block, own, c₂, sub, pooled.mono sub, e ▸ .head _, rfl⟩
  have kinds : ∀ x ∈ ℓ₂, x ∈ ℓ ∨ Silent x ∨ (∃ z, x = .pub z) ∨ x = .mark (.seat pid P.S) := fun x u => by
    rw [e] at u; simp only [List.mem_cons] at u
    rcases u with rfl | rfl | rfl | u
    exacts [.inr (.inr (.inl ⟨_, rfl⟩)), .inr (.inr (.inr rfl)), .inr (.inl trivial), .inl u]
  have tab : Tabled g ℓ₂ (grown g t [onH (.content pid P.S b K cm sum)]) := table.grow (l := [_]) (fun _ => rfl) fun z => by simp [e]
  refine tri_codeBind.2 (tri_modify.2 (tri_codeBind.2 (tri_get.2 (tri_ite.2 ⟨fun y => ?_, fun n => ?_⟩))))
  · have mate : (P.S (partner P.p), g (onH (.content pid P.S b K cm sum))) ∈ t.opens :=
      (List.mem_cons.1 (y _ (inner_iff.2 ((group_partner _).trans h.group)))).resolve_left fun u => h.ne (congrArg Prod.fst u)
    have ripe := h.ripe (t' := { grown g t [onH (.content pid P.S b K cm sum)] with opens := (i, g (onH (.content pid P.S b K cm sum))) :: t.opens })
      cap mate (e ▸ .tail _ (.head _)) (fun x u => (kinds x u).imp_right fun u => by
        rcases u with u | ⟨_, rfl⟩ | rfl
        exacts [⟨fun _ e => by subst e; exact u, fun _ _ e => by subst e; exact u⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩]) rfl rfl tab
    refine tri_codeBind.2 ((complete_tri (sum := sum) c₂ ripe).mono fun r ℓ₃ k => open_tail hv
      ⟨inv, inB, pool, block, own, k.clean, List.Subset.trans sub k.sub, h.content.mono k.sub⟩
      ⟨ripe.table.still k.table fun z => ⟨fun u => ?_, fun u => k.sub u⟩, k.sent, k.opens, k.ready, fun x u => ?_, .inr ⟨k.tosses, fun j l => ?_⟩, fun _ => k.unlock⟩ exact rfl)
    · rcases k.kinds _ u with u | u | u | ⟨_, -, _, u⟩
      exacts [u, u.elim, (nomatch u), (nomatch u)]
    · rcases k.kinds x u with u | u | u | u
      · exact (kinds x u).imp_right (·.imp_right (·.imp_right .inl))
      · exact .inr (.inl u)
      · exact .inr (.inr (.inr (.inr ⟨mate, .inl ⟨u, fun o ℓ'' z w => Done.mono (t := r.2) ⟨cm, sum, _, o.mono z, w, ((k.done hv ripe).imp
          (fun ⟨sd, pad, h₁, h₂, h₃, h₄⟩ => ⟨sd, pad, fun x => z (h₁ x), h₂, h₃, fun j l => ⟨(h₄ j l).1, z (h₄ j l).2⟩⟩)
          fun ⟨x, u⟩ => ⟨x, u.imp (z ·) fun ⟨sd, m, n⟩ => ⟨sd, z m, n⟩⟩)⟩ (List.Subset.refl _) (List.Subset.refl _)⟩⟩)))
      · exact .inr (.inr (.inr (.inr ⟨mate, .inr u⟩)))
    · exact ⟨_, k.summed ⟨j, l.trans_le ripe.size⟩ l⟩
  · refine open_tail hv h ⟨tab, rfl, rfl, List.Subset.refl _, fun x u => (kinds x u).imp_right (·.imp_right (·.imp_right .inl)), .inl rfl, fun u => (n fun l o => ?_).elim⟩
      exact rfl
    rcases eq_inB.1 (inner_iff.1 o) with rfl | rfl <;> [rcases inB_cases h.group 0 with z | z; rcases inB_cases h.group 1 with z | z] <;> rw [z]
    exacts [sits ▸ .head _, .tail _ u, sits ▸ .head _, .tail _ u]
end Ogive.Pairs.Sym
