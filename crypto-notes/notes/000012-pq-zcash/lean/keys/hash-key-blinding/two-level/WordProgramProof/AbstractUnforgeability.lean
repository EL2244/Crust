import WordProgramProof.ManyKeys
import WordProgramProof.EndTheorem
/-! Unforgeability, abstractly: a row that passes decodes to a witness, and its key is no shut key that never signed its label. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
namespace TowerProofs
theorem Ideal.log_card {A B α} (I : Ideal A B) (ω) (p : OP A B α) : ∀ D, #(I.log ω p D) ≤ #D + (p.calls (I.ans ω)).length := by
  induction p with
  | ret => exact fun _ => le_rfl
  | ask q k ih => exact fun D => (ih _ _).trans (by have := card_insert_le (I.ans ω q) D; simp only [OP.calls, List.length_cons]; omega)
theorem Fmt.Acc.all {In Out X Msg S α} {σ : Sig In Out} {F : Fmt σ X Msg S} {B x} {p : IOP Msg Out S α} {pre suf a Ψ} (c : F.Acc B x p pre suf a) : p.All Ψ → Ψ a := by
  induction c with
  | ret => exact id
  | commit _ ih => exact ih
  | send _ ih | coin _ _ _ ih | read _ _ _ ih => exact fun h => ih (h _)
theorem IOP.All.up {π α β} {Ψ : α → Prop} {Φ : β → Prop} {f : α → IOP FamilyFormats.St (FamilyFormats.Cell0 π) (List TowerField.K) β} (g : ∀ a, Ψ a → (FamilyFormats.up (f a)).All Φ) {p : IOP _ _ _ α} : p.All Ψ → (FamilyFormats.up (p.bind f)).All Φ := by
  induction p with
  | ret => exact g _
  | rej => exact id
  | commit _ _ ih => exact ih
  | send _ _ ih | coin _ _ ih | read _ _ _ ih => exact fun h _ => ih _ (h _)
namespace SlotPrograms
open FamilyFormats CosetLeafHiding Leaf
theorem Pr_eq {A B} (I : Ideal A B) {i : Fintype I.Ω} (E) : @pr _ i E = I.Pr E := by unfold pr Ideal.Pr; congr!
theorem pr_mix {π} {X : Type} [Fintype X] (E : X × (ro π).Ω → Prop) : pr E = av fun f0 => pr fun z : X × (ro π).Ω => E (z.1, mix f0 z.2) := by
  rw [pr_swap, pr_avg]
  exact (av_mix fun ω => pr fun x => E (x, ω)).trans (congrArg av (funext fun f0 => ((pr_swap fun z : X × (ro π).Ω => E (z.1, mix f0 z.2)).trans (pr_avg _)).symm))
/-- the set-up log of real calls off the slice -/
theorem setT {π} (g : FamilyFormats.St → FamilyFormats.St) (l : List FamilyFormats.St) (h : ∀ z ∈ l, kind π z = 0 ∨ 5 < kind π z) : ∃ Z, (∃ ω, ω ∈ (ro π).con Z) ∧ #Z ≤ l.length ∧ (∀ e ∈ Z, kind π e.1 = 0 ∨ 5 < kind π e.1) ∧ ∀ z ∈ l, prim π (· ∈ Z) (z, g z) := by
  let ω : (ro π).Ω := fun x _ => g (x.elim id id)
  have o : ∀ z ∈ l, own π z = (z, 0) := fun z m => own_plain π (by have := h z m; omega)
  refine ⟨l.toFinset.image ((ro π).ans ω), ⟨ω, (Ideal.mem_con _).2 (forall_mem_image.2 fun _ _ => rfl)⟩, card_image_le.trans (List.toFinset_card_le _), forall_mem_image.2 fun z m => ?_, fun z m => ⟨_, mem_image_of_mem _ (List.mem_toFinset.2 m), rfl, ?_⟩⟩
  exacts [have m := List.mem_toFinset.1 m; show kind π (own π z).1 = 0 ∨ 5 < kind π (own π z).1 from o z m ▸ h z m, congrArg (g ·.1) (o z m)]
/-- the message of step 0 -/
def hdz (z : FamilyFormats.St) : List TowerField.K := (List.range 16).map fun i => ln z (4 + i)
def lab4 (u : List TowerField.K) : Rows.D := ⟨u.getD 0 0, u.getD 1 0, u.getD 2 0, u.getD 3 0⟩
theorem pub12 (s c c' w : Dg) : (fun j => ((s.l ++ c.l ++ c'.l ++ w.l).take 12).getD (4 + j) 0) = pubR c c' := funext fun j => by rw [Nat.add_comm]; rfl
namespace Rx
variable (R : Rx)
/-- the extractor reads only columns whose first four lanes are the registers of s -/
def Keyed : Prop := ∀ T T' a, (∀ i c, (∀ k < 4, c.getD k 0 = KeccakPrograms.lo ((a.2.take 12).getD k 0)) → ((T.headD fun _ => none) i = some c ↔ (T'.headD fun _ => none) i = some c)) → R.ex T a = R.ex T' a
/-- the first 16 registers are the message of step 0 -/
def Head : Prop := ∃ l p, R.evs = .cap l :: p ∧ l.take 16 = List.replicate 16 none ∧ 16 ≤ l.countP (· = none) ∧ KeccakPrograms.hdOk 16 p = true
variable (D0 D : Finset (Ent R.κ)) (u : List TowerField.K)
/-- the program P accepts the public words u = s, c, c', rw, on calls in D0 -/
def Pass (P : KeccakPrograms.Prog) : Prop := u.length = 16 ∧ ∃ l val, P.Sat l (u.getD · 0) val ∧ ∀ j < P.ncall, sl (prim R.κ (· ∈ D0)) (KeccakPrograms.gate l j)
def On (z : R.N.fmt.Tr × (List Q × List Q)) : Prop := R.N.fmt.Acc (· ∈ D0) () (FamilyFormats.up R.tree) [] z.1 z.2 ∧ z.2.2.take 16 = u.map KeccakPrograms.e
/-- THE DECODER: one transcript on u that D0 accepts, and the tables that D opens under it -/
noncomputable def dec : ℕ → TowerField.K := let z := epsilon (R.On D0 u); R.ex (R.N.fmt.tabs (· ∈ D) () z.1) z.2
variable {R D0 D u}
theorem Pass.on {P C h ω} (p : R.Pass D0 u P) (i : R.ImplN P 16) (g : ∀ e ∈ D0, (ro ⟨false, 63, C, h⟩).Gr ω e) : R.On D0 u (epsilon (R.On D0 u)) := by
  obtain ⟨n, _, _, a, b⟩ := p
  obtain ⟨o, x, e⟩ := i _ _ _ _ a b
  obtain ⟨tr, x⟩ := (x.sl (show 64 ≤ _ by norm_num) rfl).acc (π := R.κ) (show 63 + 1 ≤ _ by norm_num) (lawF ⟨false, 63, C, h⟩ g :)
  exact epsilon_spec ⟨(tr, o), x, e.trans (List.ext_getElem (by simp [n]) fun j _ m => by simp [show j < u.length by simpa using m])⟩
theorem On.lo {z} (h : R.On D0 u z) (j) : KeccakPrograms.lo ((z.2.2.take 12).getD j 0) = (u.take 12).getD j 0 := by
  rw [show z.2.2.take 12 = (u.take 12).map KeccakPrograms.e by rw [List.map_take, ← h.2, List.take_take]; rfl]; exact (congrArg KeccakPrograms.lo (KeccakPrograms.ge _ _)).trans (KeccakPrograms.lo_e _)
theorem On.head {z} (h : R.On D0 u z) (k : R.Head) : ∃ e ∈ D0, hdz e.1 = u := by
  obtain ⟨l, p, e, a, b, c⟩ := k; obtain ⟨tr, o⟩ := z; obtain ⟨h, v⟩ := h
  rw [Rw.tree, ReferenceVerifier.treeK, e, KeccakPrograms.iop] at h
  cases h with | @send _ _ _ z _ _ h =>
  have q := KeccakPrograms.rdz_ok (ln z) l 4
  have pre : (hdz z).map KeccakPrograms.e <+: KeccakPrograms.rdz (ln z) l 4 := List.prefix_iff_eq_take.2 (List.ext_getElem (by simp [hdz]; omega) fun i u v => by
    have u : i < 16 := by simpa [hdz] using u
    have := q.2 _ a _ u; rw [KeccakPrograms.g, List.getD_eq_getElem _ _ (by omega)] at this
    simpa [hdz] using this.symm)
  have fin : ∀ {t suf}, R.N.fmt.Acc (· ∈ D0) () (FamilyFormats.up ((IOP.coin 0 fun c : Cell0 R.κ => KeccakPrograms.iop #[] R.ncap p #[] (0 + 1) ([] ++ KeccakPrograms.rdz (ln z) l 4) 0 c.2).bind (ReferenceVerifier.finK 0 R.cks))) (.msg z :: t) suf o → ∃ e ∈ D0, hdz e.1 = u := fun h => by
    have : (hdz z).map KeccakPrograms.e <+: o.2 := by
      refine h.all (Ψ := fun a : List Q × List Q => (hdz z).map KeccakPrograms.e <+: a.2) (IOP.All.up (Ψ := fun a : List Q × List Q => (hdz z).map KeccakPrograms.e <+: a.2) (fun a x => ?_) ?_)
      exacts [by unfold ReferenceVerifier.finK; split; exacts [x, trivial], fun _ => KeccakPrograms.iop_pre _ _ _ _ _ _ (.inr ⟨rfl, pre, c⟩)]
    replace : hdz z = u := (List.map_injective_iff (f := KeccakPrograms.e)).2 (fun _ _ x => by simpa only [KeccakPrograms.lo_e] using congrArg KeccakPrograms.lo x) ((List.prefix_iff_eq_take.1 this).trans v)
    cases h with | coin x m =>
    obtain ⟨_ | ⟨e, L⟩, t, y⟩ := x <;> cases (List.cons.inj y).1
    exacts [⟨_, m, this⟩, ⟨e, t.all _ (.head _), this⟩]
  dsimp only at h; split at h
  · cases h with | commit h => exact fin h
  · exact fin h
theorem dec_rel {ε} (h : R.On D0 u (epsilon (R.On D0 u))) (s : R.tree.Safe ε R.Φ []) (n : ¬ R.N.Brk (fun _ => R.tree) (fun _ => R.Φ) ε D) (v : D0 ⊆ D) : R.Rel (R.dec D0 D u) fun j => (u.take 12).getD (4 + j) 0 :=
  funext (fun j => h.lo (4 + j)) ▸ (KFm.read n).2 () _ _ s (h.1.mono _ fun _ m => v m)
theorem dec_cut {D'} (h : R.On D0 u (epsilon (R.On D0 u))) (k : R.Keyed) (c : ¬ (sig R.κ).Col (· ∈ D)) (w : D' ⊆ D) (v : ∀ e ∈ D, e ∈ D' ∨ kind R.κ e.1 ≠ 2 ∧ kind R.κ e.1 ≠ 3 ∨ kind R.κ e.1 = 2 ∧ d4 e.1 0 ≠ lab4 u) :
    R.dec D0 D u = R.dec D0 D' u := k _ _ _ fun j col x => by
  unfold Fmt.tabs; cases roots _ with
  | nil => rfl
  | cons r _ =>
    simp only [List.mapIdx_cons, List.headD_cons, R.N.fmt.tab_iff c, R.N.fmt.tab_iff fun x => c (x.mono fun _ m => w m)]
    refine ⟨?_, R.N.fmt.opens_mono (l := 0) fun _ m => w m⟩
    show (KFm.rd ..).Reads _ _ → (KFm.rd ..).Reads _ _
    unfold KFm.rd; cases Option.filter _ _; exact nofun
    exact down_cut rfl v (fun j l => (x j l).trans ((h.lo j).trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]; interval_cases j <;> rfl))) _ _
end Rx
variable {R : Rx} {Key Tk Rq Rl Sd ι α : Type} {IM J : Rq → Type} [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι]
  {π : FamilyFormats.Par} (S : Sgn π Key Rq Rl IM J Sd) (F : Key → Tk) (lab : Rq → Rows.D) (key : (ℕ → TowerField.K) → Key) (A : (ι → Tk) → GmN π ι (Key × List Sd) Rq Rl α) {n : ℕ}
/-- the game on keys and n secrets per device -/
noncomputable def Sgn.play (z : ι → Key × (Fin n → Sd)) := S.game (fun j => ((z j).1, List.ofFn (z j).2)) (A fun j => F (z j).1) (fun j => List.ofFn (z j).2) [] [] ∅
/-- at most q calls by all but one device and n requests to it, on every branch; at most Q calls in all -/
def Sgn.Cap (n q Q : ℕ) : Prop := ∀ z : ι → Key × (Fin n → Sd), (∀ i e, (S.only (fun j => ((z j).1, List.ofFn (z j).2)) i (A e) (fun j => List.ofFn (z j).2) ∅).Bd q n) ∧ ∀ ω, ((S.play F A z).calls ((ro π).ans ω)).length ≤ Q
/-- w holds the key of no shut device that never signed the label -/
def Unf (a : ι → Key) (U : List (ι × Rq)) (L : List ι) (s : Rows.D) (w : ℕ → TowerField.K) : Prop := ∀ i ∉ L, (∀ r, (i, r) ∈ U → lab r ≠ s) → key w ≠ a i
variable {F lab} {nm opn pt} {p ε : ℝ} {P} {l q Q : ℕ}
attribute [local irreducible] KFm.Brk Ideal.log Sgn.game Ideal.Pr pr Rx.dec OP.run Sig.Col
/-- the failure of Unf, for ANY function f0 off columns and masks; Z = set-up calls -/
theorem Sgn.unf {C c} {S : Sgn ⟨false, 63, C, c⟩ Key Rq Rl IM J Sd} {A : _ → GmN _ ι _ Rq Rl α} (o : S.OK F lab nm opn pt p l) (p0 : 0 ≤ p) (i : R.ImplN P 16) (k : R.Keyed ∧ R.Head) (h : S.Cap F A n q Q)
    {Z} (hZ : ∀ e ∈ Z, ¬ Wf R.κ e.1 ∧ kind R.κ e.1 ≠ 2 ∧ kind R.κ e.1 ≠ 3) (f0) : pr (fun z : (ι → Key × (Fin n → Sd)) × (ro _).Ω => let D := (ro _).log (mix f0 z.2) (S.play F A z.1) Z; ∃ y, (S.play F A z.1).run ((ro _).ans (mix f0 z.2)) = some y ∧
      ¬ (sig R.κ).Col (· ∈ D) ∧ ∃ u, R.Pass y.2.2.2 u P ∧ ¬ Unf lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) (R.dec y.2.2.2 D u)) ≤
    Fintype.card ι * (n * (2 * q + n * l) * p + Fintype.card Tk * Q / Fintype.card Key) := by
  refine (pr_mono fun z ⟨y, a, c, u, b, d⟩ => ?_).trans (Sgn.many (gs := fun D0 D => (D0.toList.take Q).map fun e => key (R.dec D0 D (hdz e.1))) o p0 (fun _ _ => by simp) (fun i e z => (h z).1 i e) f0)
  simp only [Unf, not_forall, not_not] at d
  obtain ⟨j, m, s, d⟩ := d
  rw [Ideal.log_cup] at c d
  have v := (Sgn.game_sub _ _ _ _ _ ∅ a).2 Subset.rfl
  have x := b.on i fun e m => Ideal.log_gr _ _ _ _ (fun _ m => (notMem_empty _ m).elim) e (v m)
  obtain ⟨e, w, rfl⟩ := x.head k.2
  refine ⟨j, y, a, m, fun D' t => List.mem_map.2 ⟨e, ?_, Rx.dec_cut x k.1 c (t.1.trans subset_union_right) (fun e m => (mem_union.1 m).elim (fun m => .inr (.inl (hZ e m).2)) fun m =>
    (t.2 e m).imp_right (.imp_right (.imp_right fun ⟨r, a, b⟩ => b ▸ s r a))) ▸ d⟩⟩
  rw [List.take_of_length_le ((length_toList _).trans_le ((card_le_card v).trans ((Ideal.log_card ..).trans ((zero_add _).trans_le ((h z.1).2 _)))))]; exact mem_toList.2 w
/-- UNFORGEABILITY. Keys, secrets and the function are uniform; the knowledge error is paid once. -/
theorem Sgn.euf {S : Sgn R.κ Key Rq Rl IM J Sd} {A : _ → GmN _ ι _ Rq Rl α} (o : S.OK F lab nm opn pt p l) (p0 : 0 ≤ p) (i : R.ImplN P 16) (k : R.Keyed ∧ R.Head) (h : S.Cap F A n q Q) (e0 : 0 ≤ ε) (s : R.tree.Safe ε R.Φ []) (q0 : Q ≤ 2 ^ 130) : pr (fun z : (ι → Key × (Fin n → Sd)) × (ro R.κ).Ω => ∃ y, (S.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧ ∃ u, R.Pass y.2.2.2 u P ∧
      let w := R.dec y.2.2.2 ((ro R.κ).log z.2 (S.play F A z.1) ∅) u; ¬ (R.Rel w (fun j => (u.take 12).getD (4 + j) 0) ∧ Unf lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) w)) ≤
    Q * ε + 3 / 4 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * q + n * l) * p + Fintype.card Tk * Q / Fintype.card Key) := by
  refine (pr_or (p := fun z => R.N.Brk (fun _ => R.tree) (fun _ => R.Φ) ε ((ro R.κ).log z.2 (S.play F A z.1) ∅)) (q := fun z => let D := (ro R.κ).log z.2 (S.play F A z.1) ∅; ∃ y, (S.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧
      ¬ (sig R.κ).Col (· ∈ D) ∧ ∃ u, R.Pass y.2.2.2 u P ∧ ¬ Unf lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 (lab4 u) (R.dec y.2.2.2 D u)) fun z ⟨y, a, u, b, d⟩ => or_iff_not_imp_left.2 fun c => ⟨y, a, (KFm.read c).1, u, b, fun x => d ⟨?_, x⟩⟩).trans
    (add_le_add (pr_prod (by positivity) fun z => (Pr_eq (ro R.κ) _).trans_le (R.N.rbF (show 63 + 1 ≤ _ by norm_num) (fun _ => R.tree) (fun _ => R.Φ) e0 q0 _ (h z).2)) ((pr_mix _).trans_le ((av_le (Sgn.unf key o p0 i k h fun _ m => (notMem_empty _ m).elim)).trans (av_const _).le)))
  have v := (Sgn.game_sub _ _ _ _ _ ∅ a).2 Subset.rfl
  exact Rx.dec_rel (b.on i fun e m => Ideal.log_gr _ _ _ _ (fun _ m => (notMem_empty _ m).elim) e (v m)) s c v
#print axioms Sgn.euf
end SlotPrograms
end TowerProofs
