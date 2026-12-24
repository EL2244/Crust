import MainLines.TreeAcceptance
/-! Non-vacuity: a node over a leaf, over any finite field of characteristic 2, with injective hashes. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine.Toy
open Car Sys Space
theorem past_trans {Qry Ans : Type} (t : Tree Qry Ans) : ∀ s, ∀ e ∈ t.past s, t.past e.1 ⊆ t.past s := by
  induction t with
  | leaf => intro s; exact s.elim
  | coin n μ nx ih =>
    rintro ⟨i, s⟩ e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact List.map_subset _ (ih i s e' he')
  | sample q fl fk ih1 ih2 =>
    rintro (_ | s | ⟨b, s⟩) e he
    · cases he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact List.map_subset _ (ih1 s e' he')
    · rcases List.mem_cons.mp he with rfl | he
      · exact List.nil_subset _
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact List.cons_subset_cons _ (List.map_subset _ (ih2 b s e' he'))
variable (K Lk : Type) [Field K] [Fintype K] [Fintype Lk] [Nonempty Lk]
noncomputable abbrev car : Car where
  Ty := Bool
  Hd := K × Lk
  Sl := Unit
  Port := Unit
  Msg := Unit
  Cl := K
  Sym := K
  Salt := Unit
  Chal := K × K
  NV := K → Prop
  Wit := K
  Str := ℕ
  Hash := ℕ
  Root := ℕ
  Dig := Tau Unit ℕ Unit
  Link := Lk
  K := K
  Word := K
  inhSym := ⟨0⟩
  inhChal := ⟨0⟩
  inhWord := ⟨0⟩
variable {K Lk}
noncomputable def body (Ω : K) : (car K Lk).Body :=
  ⟨(), Fintype.equivFin K Ω, fun _ => (), fun _ => Ω, fun _ => (), fun _ => []⟩
/-- A leaf (true) knows its statement. A node's column is its word; it shows a Ω a' and tests the native value. -/
def Vf (p : (car K Lk).Pre) (nv : Unit → K → Prop) : Prop :=
  if p.id = true then p.f 0 = p.hd.1 else ∃ e, p.past.head? = some e ∧ p.cl = e.ρ.1 * p.f 0 * e.ρ.2 ∧ nv () (p.f 0)
def Chk (r : (car K Lk).Rec) (Ω : K) : Prop :=
  (∀ i ≤ 1, (r.st i).d = (body (Lk := Lk) Ω).τ i) ∧ Vf (r.pre ((body Ω).τ 1) (fun _ => Ω) 1) r.nv
variable (K Lk)
noncomputable abbrev sys (W : ℝ) : Sys where
  toCar := car K Lk
  leaf id := id = true
  last _ := 1
  ℓ _ := 1
  t _ := 1
  io _ := 0
  v _ := 1
  e _ := 0
  depth _ := 0
  slots _ := {()}
  types _ _ _ := [true]
  allowed _ _ := True
  rule _ _ _ R := ∀ r ∈ R, r.id = true
  nm hd _ := hd.2
  b _ _ := 0
  law _ _ := Law.uniform _
  pos _ _ := {0}
  V p nv _ := Vf p nv
  Nat _ _ _ R _ Ω := ∀ r ∈ R, Chk r Ω
  h := id
  encLeaf z := Fintype.equivFin K z.2
  encNode z := Nat.pairEquiv z
  cap _ rt _ := rt
  D _ _ := id
  ε _ _ := 0
  B _ _ _ _ := False
  Rel _ hd _ w := w = hd.1
  Dec _ _ _ _ _ ps := ps.head?.elim 0 (·.2)
  rp _ _ _ := ⟨0, 0, 1, 1, 1, 6, 6, 6, 0, 0, 0⟩
  pt _ _ _ ρ := (fun _ => ρ.1, fun _ => ρ.2)
  mat _ _ _ Ω _ := Ω
  emb _ _ _ m := m (0, 0)
  ev cl _ := cl
  Ω p _ _ := p.f 0
  slice _ _ _ _ _ := body
  φ _ _ _ _ _ _ := True
  α _ _ _ := 1
  wn _ _ _ := 2
  wb := 2
  W := W
  W' := W
variable {K Lk} {W : ℝ}
theorem check_of {r Ω} (h : Chk r Ω) : (sys K Lk W).Check r (body Ω) := ⟨h.1, fun _ _ => ⟨rfl, rfl⟩, h.2⟩
theorem ok (h2 : (2 : K) = 0) (W0 : 0 < W) : (sys K Lk W).OK where
  leaf_inj a b e := Prod.ext rfl ((Fintype.equivFin K).injective (Fin.ext e))
  node_inj := Nat.pairEquiv.injective
  two _ := one_pos
  pos_ne _ _ := singleton_nonempty _
  pos_sub _ _ := by simp
  pos_card _ _ := le_rfl
  one_slot _ _ := rfl
  V_local r b f f' h := by simp only [Accepts, Vf, Rec.pre, h 0 (mem_singleton_self _)]; exact id
  B_small _ _ _ := (Law.P_false _).le
  ε0 _ _ := le_rfl
  ev _ := one_pos
  L r b f c l _ _ _ ps _ len cl := by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨h1, nv, ρ, h2, h3⟩ := not_not.mp fun n => List.countP_eq_zero.mp (Nat.le_zero.mp cl) x List.mem_cons_self
      (decide_eq_true n)
    exact h1.trans ((congrArg f (mem_singleton.mp h3)).trans ((if_pos l).mp h2))
  cov _ A _ h := (Law.P_mono _ fun _ s => by simpa [card_eq_zero.mp (Nat.lt_one_iff.mp h)] using s).trans (Law.P_false _).le
  io _ := one_pos
  pt _ _ _ p p' _ := by
    have : ∀ p : (Fin 1 → K) × (Fin 1 → K), (Law.uniform (K × K)).P (fun ρ => ((fun _ => ρ.1, fun _ => ρ.2) : _ × _) = p) = _ :=
      fun p => (congrArg _ (funext fun ρ => by simp [Prod.ext_iff, funext_iff])).trans (Law.P_uniform_eq (p.1 0, p.2 0))
    exact (this p).trans (this p').symm
  shape _ _ _ := rfl
  N r b f c R nl _ _ acc nv _ := by
    obtain ⟨_, ⟨⟩, h1, h2⟩ := (if_neg nl).mp acc
    exact ⟨⟨fun j x hx => check_of ((congrFun nv _).mp h2 x (List.mem_of_getElem? hx)), trivial⟩,
      h1.trans (by simp [Sys.eval, FiniteLaws.Par.bil, Rec.pre])⟩
  rp _ _ _ := ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Or.inr ⟨h2, le_rfl⟩⟩, by norm_num [RP.α, RP.β]⟩
  wn1 _ _ _ := one_le_two
  wb _ _ _ _ := by simp only [Sys.wh, Sys.w]; split_ifs <;> norm_num
  W0 := W0
  W0' := W0
theorem weights : (sys K Lk W).Weights 0 := ⟨fun _ _ _ => le_rfl, fun _ _ _ => by norm_num, fun _ _ _ R h =>
  (List.sum_eq_zero (List.forall_mem_map.mpr fun r hr => by simp [Sys.w, h r hr])).le⟩

variable (W) (x : K) (l0 : Lk) (m : Option (K × K))
noncomputable def mk (id : Bool) (l : Lk) (a a' : Lk × K × K) (cl : K) (nv : K → Prop) : (car K Lk).Rec :=
  ⟨id, (x, l), fun i => if i = 1 then ⟨(body (Lk := Lk) x).τ 1, cl, a'.1, a'.2⟩ else ⟨(body (Lk := Lk) x).τ 0, 0, a.1, a.2⟩,
    fun _ => nv⟩
noncomputable def rL (a a' : Lk × K × K) := mk x true l0 a a' 0 fun _ => True
noncomputable def rN (r : (car K Lk).Rec) (n a a' : Lk × K × K) :=
  mk x false n.1 a a' (a.2.1 * x * a.2.2) fun Ω => ∀ r' ∈ [r], Chk r' Ω
/-- The leaf's challenges are sampled (m = none) or programmed. -/
noncomputable def tree : Tree (sys K Lk W).Ask (sys K Lk W).Ans :=
  .sample ((rL x l0 (l0, 0) (l0, 0)).q 0, m) .leaf fun a1 => .sample ((rL x l0 a1 a1).q 1, m) .leaf fun a2 =>
  .sample (.name [(sys K Lk W).key (rL x l0 a1 a2)], none) .leaf fun n =>
  .sample ((rN x (rL x l0 a1 a2) n n n).q 0, none) .leaf fun a3 => .sample ((rN x (rL x l0 a1 a2) n a3 a3).q 1, none) .leaf
    fun _ => .leaf
def oL (r : (car K Lk).Rec) : (car K Lk).Occ := .mk r (fun _ => some 0) fun _ j => j.elim0
def oN (r' r : (car K Lk).Rec) : (car K Lk).Occ := .mk r' (fun _ => some 1) fun _ _ => oL r
noncomputable def tops : (tree W x l0 m).Run → List ((car K Lk).Occ × (car K Lk).Body)
  | .inr ⟨a1, .inr ⟨a2, .inr ⟨n, .inr ⟨a3, .inr ⟨a4, _⟩⟩⟩⟩⟩ => [(oN (rN x (rL x l0 a1 a2) n a3 a4) (rL x l0 a1 a2), body x)]
  | _ => []
noncomputable def sims : (tree W x l0 m).Run → List ((car K Lk).Rec × (car K Lk).Body)
  | .inr ⟨a1, .inr ⟨a2, _⟩⟩ => [(rL x l0 a1 a2, body x)]
  | _ => []
theorem chk (id l a a' cl nv) (h : Vf ((mk x id l a a' cl nv).pre ((body x).τ 1) (fun _ => x) 1) fun _ => nv) :
    Chk (Lk := Lk) (mk x id l a a' cl nv) x := ⟨fun i hi => by interval_cases i <;> rfl, h⟩
theorem tops_ok (H) : ∀ z ∈ tops W x l0 m H, Acc (S := sys K Lk W) ((tree W x l0 m).qlog H) z.1 ∧ (sys K Lk W).Check z.1.rc z.2 := by
  rcases H with _ | ⟨a1, _ | ⟨a2, _ | ⟨n, _ | ⟨a3, _ | ⟨a4, _⟩⟩⟩⟩⟩
  iterate 5 exact fun _ h => by cases h
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  refine ⟨⟨⟨⟨fun i hi => if_neg (ne_of_gt hi), fun i hi => ⟨none, ?_⟩⟩, trivial, fun l => (by cases l), ?_⟩, fun _ _ =>
    ⟨⟨⟨fun i hi => if_neg (ne_of_gt hi), fun i hi => ⟨m, ?_⟩⟩, trivial, fun _ _ _ => rfl, fun _ _ _ =>
      ⟨mem_singleton_self _, fun n => absurd rfl n⟩⟩, fun _ j => j.elim0⟩⟩, check_of (chk x _ _ _ _ _ _ ⟨_, rfl, rfl,
        List.forall_mem_singleton.mpr (chk x true _ _ _ _ _ rfl)⟩)⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    exacts [.tail _ (.tail _ (.tail _ (.head _))), .tail _ (.tail _ (.tail _ (.tail _ (.head _))))]
  · rintro c _ ⟨⟩
    exact ⟨mem_singleton_self _, fun _ => ⟨rfl, ⟨none, n.2, .tail _ (.tail _ (.head _))⟩, rfl, by
      simp [oL, Occ.rc, rL, mk]⟩⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    exacts [.head _, .tail _ (.head _)]
noncomputable def flds (s : (tree W x l0 m).Fork) : Finset Lk := (((tree W x l0 m).past s).map (·.2.1)).toFinset
def Needed (H : (tree W x l0 m).Run) (a : (sys K Lk W).Item) : Prop :=
  (¬ Clash (tree W x l0 m) (flds W x l0 m) H ∧ True) ∧ Placed (tops W x l0 m H) a.o a.par ∧
    (sys K Lk W).Fresh ((tree W x l0 m).qlog H) a.rc ∧ a.o.content a.c ≠ none
theorem rule (H) : type_of% (need_exists (tree W x l0 m) H (Needed W x l0 m H) fun _ h => h.2.2.1) :=
  need_exists _ H _ fun _ h => h.2.2.1
noncomputable def M : Main (sys K Lk W) where
  t := tree W x l0 m
  fresh := by
    rintro (_ | ⟨a1, _ | ⟨a2, _ | ⟨n, _ | ⟨a3, _ | ⟨a4, _⟩⟩⟩⟩⟩) <;> simp [tree, Tree.qlog, Tree.log, Tree.qry, Rec.q, rL, rN, mk]
  prog := by
    rintro (_ | ⟨a1, _ | ⟨a2, _ | ⟨n, _ | ⟨a3, _ | ⟨a4, _⟩⟩⟩⟩⟩) q ρ a h <;> simp [tree, Tree.qlog, Tree.log, Tree.qry] at h
    all_goals
      rcases h with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩
      all_goals exact ⟨_, _, _, _, _, rfl, rfl, fun _ e => by cases e <;> exact ⟨_, _, _, .head _⟩⟩
  flds := flds W x l0 m
  flds_own := by
    rintro (_ | ⟨⟨⟩⟩ | ⟨a1, _ | ⟨⟨⟩⟩ | ⟨a2, _ | ⟨⟨⟩⟩ | ⟨n, _ | ⟨⟨⟩⟩ | ⟨a3, _ | ⟨⟨⟩⟩ | ⟨a4, ⟨⟩⟩⟩⟩⟩⟩) k h
    all_goals simp_all [flds, tree, Tree.past, Tree.qry, Sys.Field, Rec.q, rL, rN, mk, Sys.key]
  flds_mono s e he _ hk := List.mem_toFinset.mpr (List.map_subset _ (past_trans _ s e he) (List.mem_toFinset.mp hk))
  tops := tops W x l0 m
  sims := sims W x l0 m
  Read _ := True
  accepted H _ _ h := (acc_placed _ (fun z hz => (tops_ok W x l0 m H z hz).1) h).2
  top_ok H _ z hz := (tops_ok W x l0 m H z hz).2
  sim_ok := by
    rintro (_ | ⟨a1, _ | ⟨a2, _⟩⟩) z h
    iterate 2 cases h
    obtain rfl := List.mem_singleton.mp h
    exact check_of (chk x true _ _ _ _ _ rfl)
  Need H := (rule W x l0 m H).choose
  need_ok H := (rule W x l0 m H).choose_spec.1
  need_one H := (rule W x l0 m H).choose_spec.2.1
  need_all H nc _ o p c pl fr lv := (rule W x l0 m H).choose_spec.2.2 ⟨o, c, p⟩ ⟨⟨nc, trivial⟩, pl, fr, lv⟩
theorem hQ : ∀ H, (M W x l0 m).t.nq H ≤ 5 := by
  rintro (_ | ⟨a1, _ | ⟨a2, _ | ⟨n, _ | ⟨a3, _ | ⟨a4, _⟩⟩⟩⟩⟩) <;> simp [M, tree, Tree.nq]
theorem hT : ∀ s, #((M W x l0 m).flds s) ≤ 5 := by
  rintro (_ | ⟨⟨⟩⟩ | ⟨a1, _ | ⟨⟨⟩⟩ | ⟨a2, _ | ⟨⟨⟩⟩ | ⟨n, _ | ⟨⟨⟩⟩ | ⟨a3, _ | ⟨⟨⟩⟩ | ⟨a4, ⟨⟩⟩⟩⟩⟩⟩)
  all_goals exact (List.toFinset_card_le _).trans (by simp [tree, Tree.past])
theorem work (W0 : 0 < W) : (M W x l0 m).Work (5 : ℕ) 5 :=
  Main.work_of_inj _ (fun _ _ _ _ h => h) (fun _ _ h => h) (div_nonneg (Nat.cast_nonneg _) W0.le)
theorem max (W0 : 0 < W) : (sys K Lk W).Max ((sys K Lk W).Λ (5 : ℕ) (1 + 0) ((sys K Lk W).F + 0)) (54 / Fintype.card K + 920 / W) := by
  have u : 0 < W⁻¹ := inv_pos.mpr W0
  have q : 0 ≤ (Fintype.card K : ℝ)⁻¹ := by positivity
  refine ⟨by positivity, fun id hd _ i hi => ?_⟩
  have e : (sys K Lk W).Ξ id hd () = 9 / W := (max_eq_left (by positivity)).trans (by simp; ring)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> cases id <;>
    simp [Sys.Λ, e, Sys.w, Sys.wh, Sys.F, RP.ζ, RP.n, RP.β, ind, div_eq_mul_inv] <;> linarith
/-- Full runs have probability 1. On a full run without a clash the node is needed, and so is the leaf if it was sampled. -/
theorem full : (M W x l0 m).law.P (fun H => tops W x l0 m H ≠ []) = 1 ∧ ∀ H, tops W x l0 m H ≠ [] → (M W x l0 m).Open H →
    (∃ z ∈ sims W x l0 m H, ∃ a, ((z.1.q 0, m), a) ∈ (M W x l0 m).L H) ∧
    ∀ id, (id = true → m = none) → ∃ a ∈ (M W x l0 m).Need H, a.rc.id = id := by
  constructor
  · have g : ∀ q, (sys K Lk W).oracle.γ q = 1 := fun q => by simp only [oracle]; split <;> simp
    iterate 5 refine (Tree.E_sample _ _).trans (Eq.trans (by rw [g, sub_self, zero_mul, zero_add, one_mul])
      ((sum_congr rfl fun _ _ => congrArg _ ?_).trans (Law.E_const _ 1)))
    exact (Law.E_congr _ fun _ => ind_pos (List.cons_ne_nil _ _)).trans (Law.E_const _ 1)
  · rintro (_ | ⟨a1, _ | ⟨a2, _ | ⟨n, _ | ⟨a3, _ | ⟨a4, _⟩⟩⟩⟩⟩) h op
    iterate 5 exact absurd rfl h
    refine ⟨⟨_, .head _, _, .head _⟩, fun id e => ?_⟩
    cases id
    · exact ((M W x l0 m).need_all _ op.1 trivial _ _ () (.top (.head _)) ⟨_, .tail _ (.tail _ (.tail _ (.head _)))⟩
        (Option.some_ne_none _)).imp fun a h => ⟨h.1, (Rec.of_q h.2.1).1⟩
    · obtain rfl := e rfl
      exact ((M W x l0 none).need_all _ op.1 trivial _ _ () (.kid () ⟨0, one_pos⟩ (.top (.head _))) ⟨_, .head _⟩
        (Option.some_ne_none _)).imp fun a h => ⟨h.1, (Rec.of_q h.2.1).1⟩
end TapeTheorems.CompiledLine.Toy
