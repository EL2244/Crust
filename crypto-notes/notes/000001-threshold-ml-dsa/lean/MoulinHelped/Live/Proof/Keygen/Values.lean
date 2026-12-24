import MoulinHelped.Live.Proof.Keygen.Plan
import MoulinHelped.Live.Proof.NoFinding.AfterCommit
import MoulinHelped.Live.Proof.NoFinding.Alike
import MoulinHelped.Proof.Fast.AlgTag
import MoulinHelped.Proof.Fast.AlgTerms
import MoulinHelped.Proof.Packed.FindRunDeal
open MoulinMajority
open Moulin MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {β γ : Type} {g : Oracles} {t : Task G} {i : Party G} {o : Party G → OutputShares}

def caught : PostCommit G β → PostCommit G (Option β)
  | .done b => .done (some b)
  | .fail => .done none
  | .send f k => .send f fun r l => caught (k r l)
  | .ask x k => .ask x fun y => caught (k y)
def joined : Finding G ⊕ Option (Option β) × (Party G → ℕ) → Finding G ⊕ Option β × (Party G → ℕ) := Sum.map id fun y => (y.1.join, y.2)
theorem lateD_caught (S : Finset (Party G)) (p : PostCommit G β) : ∀ v x new opens c due,
    coordAfterCommitWith false t i S p v x new opens c due = joined <$> coordAfterCommitWith false t i S (caught p) v x new opens c due := by
  have last (b : Option β) (v x c) : lastReply t S false b v x c = joined <$> lastReply t S false (some b) v x c := by
    simp only [lastReply, _root_.map_bind, map_pure]
    congr 1; funext y; split_ifs <;> rfl
  induction p with
  | done b => intros; rw [caught, lateD_done, lateD_done, last]
  | fail => intros; rw [caught, lateD_fail, lateD_done, last]
  | ask y k ih => intros; rw [caught, coordAfterCommitWith, coordAfterCommitWith]; simp only [_root_.map_bind, ← ih]
  | send f k ih =>
    intros
    rw [caught, lateD_fly, lateD_fly, _root_.map_bind]
    congr 1; funext y
    dsimp only
    split_ifs <;> try rfl
    all_goals cases tested t f (bodies y.2.1) <;> first | rfl | exact ih ..
def Echoes : PostCommit G β → Prop
  | .send f k => f.echo ≠ ∅ ∧ ∀ r l, Echoes (k r l)
  | .ask _ k => ∀ y, Echoes (k y)
  | _ => True
theorem lateD_some {keep S} (p : PostCommit G β) : ∀ {v x new opens c due m z}, Echoes p →
    Gives (strict G g) (coordAfterCommitWith keep t i S (caught p) v x new opens c due) m z fun y _ _ => ∀ c', y ≠ .inr (none, c') := by
  have any {α : Type} {p : Coordinator G α} {m z} : Gives (strict G g) p m z fun _ _ _ => True :=
    Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => trivial
  have last (b : Option β) {v x c m z} : Gives (strict G g) (lastReply t S keep (some b) v x c) m z fun y _ _ => ∀ c', y ≠ .inr (none, c') :=
    Gives.bind (any.mono fun y _ _ _ => Gives.pure fun c' => by split_ifs <;> nofun)
  induction p with
  | done b => intros; rw [caught, lateD_done]; exact last _
  | fail => intros; rw [caught, lateD_done]; exact last _
  | ask y k ih => intro v x new opens c due m z h; rw [caught, coordAfterCommitWith]; exact Gives.bind (any.mono fun a _ _ _ => ih _ (h _))
  | send f k ih =>
    intro v x new opens c due m z h
    rw [caught, lateD_fly]
    refine Gives.bind (any.mono fun y _ _ _ => ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives (fun _ => Gives.pure nofun) fun _ => ?_)
    cases tested t f (bodies y.2.1)
    · exact Gives.pure nofun
    · exact ite_gives (fun e => absurd e h.1) fun _ => ih _ _ (h.2 _ _)
theorem echoes_key (ok : t.Ok) (hn : t.receivers = ∅) (rid r) : Echoes (keyTests t i rid r) := by
  have ne := ok.2.1.ne_empty
  have el {δ : Type} (x : Option δ) (k : δ → PostCommit G Unit) (h : ∀ y, Echoes (k y)) : Echoes (x.elim .fail k) := by cases x; exacts [trivial, h _]
  dsimp only [keyTests]
  rw [opened_bind]
  refine ⟨ne, fun _ _ => el _ _ fun _ _ _ => ?_⟩
  change Echoes (openBatched t i _ _ _ _ >>= _)
  rw [spread_bind']
  refine ⟨ne, fun _ _ => el _ _ fun _ => ⟨ne, fun _ _ => el _ _ fun _ => ?_⟩⟩
  simp only [st_require_bind]
  split_ifs <;> try trivial
  simp only [tested_eq, testedKey, testedGap, testedTest, tagList_eq ok hn, opened_bind]
  refine ⟨ne, fun _ _ => el _ _ fun _ => ⟨ne, fun _ _ => el _ _ fun _ => ⟨ne, fun _ _ => el _ _ fun _ => ⟨ne, fun _ _ => el _ _ fun _ => ?_⟩⟩⟩⟩
  unfold require
  split_ifs <;> trivial

variable {fin : Option β → (Party G → PostCommit G γ) → Prop} (hG : G.Ok) (ok : t.Ok)
include hG ok in
theorem list_true {x₀ : OutputShares → Vals} {x : Party G → OutputShares → Vals} {step} {step' : Party G → Step} {k : (ℕ → Vals) → PostCommit G β} {k' : Party G → (ℕ → Vals) → PostCommit G γ}
    {A} (hA : ∀ j ∈ t.parties, x j (o j) = curve t.f A (G.point j))
    (h : ∀ c, (∀ m ≤ t.f, c m = A m) → AlikeA g t i o fin false (caught (k c)) (k' · c) none) :
    AlikeA g t i o fin false (caught (.send (listFlight t i x₀ step) fun _ l => (fit G.point t.parties t.f l).elim .fail k))
      (fun j => .send (listFlight t j (x j) (step' j)) fun _ l => (fit G.point t.parties t.f l).elim .fail (k' j)) none := by
  refine ⟨Subset.refl _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun b hb => ?_⟩
  have e (j) (hj : j ∈ t.parties) : shownAt (listFlight t i x₀ step) b j = x j (o j) := by
    simp [shownAt, listFlight, ok.2.1.ne_empty, hb j hj, hj]
  refine ⟨nofun, ?_, fun a f _ _ => ?_⟩
  · unfold tested
    split_ifs
    exacts [fit_isSome.2 ⟨A, fun j hj => (e j hj).trans (hA j hj)⟩, rfl]
  simp only [hubEntries, listFlight, Bool.false_eq_true, if_false, and_false]
  have on (j) (hj : j ∈ t.parties) : (formReply t false a b {}).broadcast.list j = curve t.f A (G.point j) := by
    rw [← hA j hj]; simp [formReply, hj, hb j hj, listFlight]
  obtain ⟨c, hc⟩ := fit_of_curve on
  rw [hc]
  exact h c (fit_unique ((point_injOn hG _).mono (coe_subset.2 ok.1)) (fun a _ => (point_le hG a).2)
    (f_lt hG ok).2 hc on)
include hG ok in
theorem spread_true {n x more step} {k : Vals × Vals → PostCommit G β} {k' : Party G → Vals × Vals → PostCommit G γ} {A M}
    (hA : ∀ j ∈ t.parties, x (o j) = curve t.f A (G.point j)) (hM : ∀ j ∈ t.parties, more (o j) = curve t.f M (G.point j))
    (h : AlikeA g t i o fin false (caught (k (cut n (A 0), M 0))) (k' · (cut n (A 0), M 0)) none) :
    AlikeA g t i o fin false (caught (openBatched t i n x more step >>= k)) (fun j => openBatched t j n x more step >>= k' j) none := by
  simp only [spread_bind']
  refine ⟨Subset.refl _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun i hi => if_pos hi⟩, fun b hb => ?_⟩
  have e (j) (hj : j ∈ t.parties) : shownAt (spreadFlight t n x step) b j = curve t.f (fun m => cut n (A m)) (G.point j) := by
    rw [shownAt, if_pos (.inl rfl), hb j hj]
    exact (congrArg (cut n) (hA j hj)).trans (map_curve (cutL n) ..)
  refine ⟨nofun, by rw [tested, if_pos (.inl rfl)]; exact fit_isSome.2 ⟨_, e⟩, fun a F hF _ => ?_⟩
  rw [tested, if_pos (.inl rfl)] at hF
  have inj : Set.InjOn G.point t.parties := (point_injOn hG _).mono (coe_subset.2 ok.1)
  have top (a) (_ : a ∈ t.parties) : G.point a ≤ 128 := (point_le hG a).2
  have many : t.f + 1 ≤ #t.parties := (f_lt hG ok).2
  have F0 : F 0 = cut n (A 0) := fit_unique inj top many hF e 0 (Nat.zero_le _)
  have own (j : Party G) : ∃ c, fit G.point t.parties t.f (fun i => codeword t.f (b i).toCoordinator (G.point j)) = some c ∧
      c 0 = codeword t.f (F 0) (G.point j) := by
    have on (i) (hi : i ∈ t.parties) : codeword t.f (b i).toCoordinator (G.point j) =
        curve t.f (fun m => codeword t.f (F m) (G.point j)) (G.point i) :=
      (congrArg (codeword t.f · _) (fit_spec hF i hi)).trans (map_curve (symbolsL _ _) ..)
    obtain ⟨c, hc⟩ := fit_of_curve on
    exact ⟨c, hc, fit_unique inj top many hc on 0 (Nat.zero_le _)⟩
  choose c hc c0 using own
  simp only [hubEntries, spreadFlight, formReply, if_true, hc, Option.elim, c0, F0, Bool.false_eq_true, false_and, if_false]
  refine list_true hG ok (A := fun m => cat (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (groups t.f (cut n (A 0)) m) (M m))
    (fun j hj => by rw [symbols_eq, hM j hj, cat_curve]) fun c' hc' => ?_
  have e1 : (cut n fun e => c' (e % (t.f + 1)) (e / (t.f + 1))) = cut n (A 0) := by
    funext e
    have le : e % (t.f + 1) ≤ t.f := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    simp only [cut, hc' _ le, cat, groups, Nat.div_add_mod]
    ext <;> dsimp only <;> split_ifs with h1 h2 <;> first | rfl | exact absurd (Packed.Tru.div_lt_per (c := t.f + 1) (Nat.succ_pos _) h1) h2
  rw [e1, hc' 0 (Nat.zero_le _), skip_cat]
  exact h
include hG ok in
theorem LinedOn.through (hn : t.receivers = ∅) (ho : LinedOn t o) {x : OutputShares → Vals} (hx : Lin x) (hp : Blind x) :
    ∃ A, (∀ j ∈ t.parties, x (o j) = curve t.f A (G.point j)) ∧ A 0 = x (secretOf t.parties t.f o) :=
  let ⟨A, hA⟩ := ho.onLine hx hp
  ⟨A, hA, curve_total hG ok hn hx fun j hj => hA j (mem_sdiff.1 hj).1⟩
include hG ok in
theorem LinedOn.throughA (hn : t.receivers = ∅) (ho : LinedOn t o) {x L : OutputShares → Vals} (hx : Aff x L) (hp : Blind x) :
    ∃ A, (∀ j ∈ t.parties, x (o j) = curve t.f A (G.point j)) ∧ A 0 = x (secretOf t.parties t.f o) := by
  obtain ⟨A, hA, e⟩ := ho.through hG ok hn hx.1 fun o => add_right_cancel ((hx.2 _).symm.trans ((hp o).trans (hx.2 o)))
  refine ⟨fun k => A k + if k = 0 then x 0 else 0, fun j hj => ?_, by rw [hx.2 (secretOf _ _ _), ← e]; rfl⟩
  rw [hx.2, hA j hj]
  simp only [curve, smul_add, sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h)]
  simp
include hG ok in
theorem tag_true (hn : t.receivers = ∅) (ho : LinedOn t o) {X L : OutputShares → Vals} (hX : Aff X L) (bX : Blind X) {of} {of' : Party G → ℕ}
    (tags : TrueTags (X (secretOf t.parties t.f o))) {k' : Party G → PostCommit G γ} {fin : Option Unit → (Party G → PostCommit G γ) → Prop}
    (h : fin (some ()) k') : let s := triples (secretOf t.parties t.f o)
    AlikeA g t i o fin false (caught (tagTest t i of 6 X s 0)) (fun j => tagTest t j (of' j) 6 X s 0 >>= fun _ => k' j) none := by
  intro s
  have bT := blind_name .tagTest nofun nofun
  unfold Blind at bT bX
  simp only [tested_eq, testedKey, testedGap, testedTest, PartySteps.st_bind_assoc]
  simp only [tagList_eq ok hn, opened_bind, st_require_bind]
  obtain ⟨A₁, h₁, -⟩ := ho.through hG ok hn (lin_entryCoin 6) fun o => by simp only [entryCoin, bT]
  refine list_true hG ok h₁ fun c₁ _ => ?_
  generalize MoulinMajority.wide (c₁ 0) = r
  obtain ⟨A₂, h₂, e₂⟩ := ho.throughA hG ok hn (aff_entryKey (r := r) (more := 0) hX ⟨Lin.zero', fun _ => by simp⟩) fun o => by
    simp only [entryKey, bT, bX, Pi.zero_apply]
  refine list_true hG ok h₂ fun c₂ hc₂ => ?_
  rw [hc₂ 0 (Nat.zero_le _), e₂]
  generalize hl : entryKey X 0 r (secretOf t.parties t.f o) = l
  obtain ⟨A₃, h₃, e₃⟩ := ho.throughA hG ok hn (aff_entryGap (r := r) hX s l) fun o => by simp only [entryGap, bT, bX]
  refine list_true hG ok h₃ fun c₃ hc₃ => ?_
  have hy : MoulinMajority.wide (c₃ 0) = 0 - element (secretOf t.parties t.f o .tagTest) 4 := by
    rw [hc₃ 0 (Nat.zero_le _), e₃, entryGap_true X s _ (by rw [← hl]; exact entryKey_zero _ _ _) (by rw [← hl]; exact entryKey_one _ _ _),
      tags.gap, sub_self]
    ring
  rw [hy]
  obtain ⟨A₄, h₄, e₄⟩ := ho.throughA hG ok hn (aff_entryTest s (0 - element (secretOf t.parties t.f o .tagTest) 4)) fun o => by simp only [entryTest, bT]
  refine list_true hG ok h₄ fun c₄ hc₄ => ?_
  have z : MoulinMajority.wide (c₄ 0) = 0 := by rw [hc₄ 0 (Nat.zero_le _), e₄, entryTest_true s _ 0, sub_self, mul_zero, zero_add]
  simp only [require, z, if_true]
  exact h

theorem small_cast {x : ℤ} (h : |x| ≤ 8 * 10 ^ 12 + 10 ^ 6) : ((x : Fp)).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by have := abs_le.1 h; constructor <;> simp only [Moulin.P] <;> push_cast <;> omega⟩
theorem tie_holds (w : Weights) (mv bits W' : Vals) (short : ∀ k < 1280, |(mv k).1.valMinAbs| ≤ 4) (ok : WideOk W') {S : Vals}
    (hS : cut (1301, 1301) S = cut (1301, 1301) (((1, -1) : Twin) • (mv - W'))) (l : Fin 21) : let y := cat (2, 0) bits (rowsOn w mv)
    ((((y (2 + l)).1 - (S (1280 + l)).1).valMinAbs - weigh w (fun k => (S k).1.valMinAbs) l : ℤ) : Fq) = (y l).2 + (rowsOn w S l).2 := by
  obtain ⟨W, hW⟩ := ok
  have hl := l.2
  have S1 (k) (hk : k < 1301) : (S k).1 = (mv k).1 - W k := by simpa [cut, hk, (hW k hk).2] using congrArg (fun v => (v k).1) hS
  have S2 (k) (hk : k < 1301) : (S k).2 = -((mv k).2 - W k) := by simpa [cut, hk, (hW k hk).2] using congrArg (fun v => (v k).2) hS
  have dq (k : Fin (5 * 256)) : (S k).1.valMinAbs = (mv k).1.valMinAbs - W k := by
    have := k.2
    rw [S1 k (by omega), ← small_cast (x := (mv k).1.valMinAbs - W k) ((abs_sub _ _).trans (by
      have := short k (by omega); have := (hW k (by omega)).1; omega))]
    push_cast; rfl
  have gs (i : Fin (5 * 256)) : |((w l i).val - 128 : ℤ) * (mv i).1.valMinAbs| ≤ 512 := by
    have h1 := short i i.2
    have h2 : |((w l i).val - 128 : ℤ)| ≤ 128 := by have := (w l i).2; rw [abs_le]; omega
    rw [abs_mul]; nlinarith [abs_nonneg ((w l i).val - 128 : ℤ), abs_nonneg (mv i).1.valMinAbs]
  have sum : |∑ i : Fin (5 * 256), ((w l i).val - 128 : ℤ) * (mv i).1.valMinAbs| ≤ 655360 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => gs i).trans (by simp))
  have row (v : Vals) : rowsOn w v l = ∑ i : Fin (5 * 256), ((w l i).val - 128 : ℤ) • v i + v (1280 + l) := by
    have e : Fin.ofNat 21 l.val = l := Fin.ext (Nat.mod_eq_of_lt hl)
    simp only [rowsOn, cut, hl, if_true, e]
  have row1 (v : Vals) : (rowsOn w v l).1 = ∑ i : Fin (5 * 256), (((w l i).val - 128 : ℤ) : Fp) * (v i).1 + (v (1280 + l)).1 := by
    rw [row, Prod.fst_add, Prod.fst_sum]; simp only [Prod.smul_fst]; simp only [zsmul_eq_mul]
  have row2 (v : Vals) : (rowsOn w v l).2 = ∑ i : Fin (5 * 256), (((w l i).val - 128 : ℤ) : Fq) * (v i).2 + (v (1280 + l)).2 := by
    rw [row, Prod.snd_add, Prod.snd_sum]; simp only [Prod.smul_snd]; simp only [zsmul_eq_mul]
  intro y
  have y1 : (y (2 + l)).1 - (S (1280 + l)).1 =
      ((∑ i : Fin (5 * 256), ((w l i).val - 128 : ℤ) * (mv i).1.valMinAbs + W (1280 + l) : ℤ) : Fp) := by
    rw [show (y (2 + l)).1 = (rowsOn w mv l).1 by simp [y, cat, show ¬ 2 + l.val < 2 by omega], row1, S1 _ (by omega)]
    push_cast [ZMod.coe_valMinAbs]; ring
  rw [y1, small_cast ((abs_add_le _ _).trans (by have := (hW (1280 + l) (by omega)).1; omega)), weigh,
    show (y l).2 = (rowsOn w mv l).2 by simp [y, cat], row2, row2]
  have s2 (i : Fin (5 * 256)) : (S i).2 = -((mv i).2 - W i) := S2 i (by have := i.2; omega)
  simp only [dq, s2, S2 _ (show 1280 + l.val < 1301 by omega)]
  push_cast
  simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]
  ring

theorem alike_tests {A B F : Prop} {p : PostCommit G Unit} {k' : Party G → PostCommit G γ} {P : (Party G → PostCommit G γ) → Prop} (h : ¬ (A ∧ B) → F)
    (hP : AlikeA g t i o (fun b q => (b = none → F) ∧ (b ≠ none → P q)) false (caught p) k' none) :
    AlikeA g t i o (fun b q => (b = none → F) ∧ (b ≠ none → P q)) false (caught (require A >>= fun _ => require B >>= fun _ => p))
      (fun j => require A >>= fun _ => require B >>= fun _ => k' j) none := by
  simp only [st_require_bind]
  split_ifs with a b
  exacts [hP, ⟨fun _ => h fun e => b e.2, fun e => absurd rfl e⟩, ⟨fun _ => h fun e => a e.1, fun e => absurd rfl e⟩]
include hG ok in
theorem key_true (hn : t.receivers = ∅) (ho : LinedOn t o) {rid r} {no of : Party G → ℕ} {W' : Vals}
    (hS : cut (1301, 1301) r.sum = cut (1301, 1301) (((1, -1) : Twin) • (movedValues (secretOf t.parties t.f o) - W')))
    (hT : skip (1301, 1301) r.sum = tagRelations (secretOf t.parties t.f o)) :
    AlikeA g t i o (fun b q => (b = none → ¬ (KeyFine g (secretOf t.parties t.f o) ∧ WideOk W')) ∧ (b ≠ none → ∃ rho T share, ∀ j,
        q j = (fun _ => none) <$> storing t.parties ⟨no j, of j, t.committee, rho, T⟩ share)) false (caught (keyTests t i rid r))
      (fun j => (fun _ => (none : Option ReadyBatch)) <$> keyRest t j rid (no j) (of j) r) none := by
  refine AlikeA.map (fin := fun b q => (b = none → ¬ (KeyFine g (secretOf t.parties t.f o) ∧ WideOk W')) ∧ (b ≠ none → ∃ rho T share, ∀ j,
      q j = storing t.parties ⟨no j, of j, t.committee, rho, T⟩ share)) (q := fun j => keyRest t j rid (no j) (of j) r) _
    (fun _ _ h => ⟨h.1, fun e => let ⟨rho, T, share, h⟩ := h.2 e; ⟨rho, T, share, fun j => congrArg _ (h j)⟩⟩) ?_
  have blind (x : MoulinHelped.Output) (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) (o : OutputShares) : Function.update (Function.update o .pad 0) .wideMask 0 x = o x := by
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have movedB (o : OutputShares) : movedValues (Function.update (Function.update o .pad 0) .wideMask 0) = movedValues o := by
    unfold movedValues; rw [blind .key nofun nofun, blind .tieMask nofun nofun]
  obtain ⟨A₁, h₁, e₁⟩ := ho.through hG ok hn (Lin.name .seedCoin) (blind_name .seedCoin nofun nofun)
  dsimp only [keyTests]
  simp only [keyRest_eq, opened_bind]
  refine list_true hG ok h₁ fun c hc => ?_
  rw [hc 0 (Nat.zero_le _), e₁]
  refine AlikeA.ask (fun _ e => nomatch e) (AlikeA.ask (fun _ e => nomatch e) ?_)
  obtain ⟨A₂, h₂, e₂⟩ := ho.through hG ok hn (lin_tzPoints (g (.a (rhoOf fun l => (secretOf t.parties t.f o .seedCoin l).1))))
    fun o => by simp only [publicVectorShares, blind .key nofun nofun, blind .quotient nofun nofun]
  obtain ⟨A₃, h₃, e₃⟩ := ho.through hG ok hn (Lin.cat (2, 0) (Lin.name .testBits) (lin_rowsOn (g (.tie rid fun l => (secretOf t.parties t.f o .seedCoin l).1)) lin_moved))
    fun o => by simp only [blind .testBits nofun nofun, movedB]
  refine spread_true hG ok h₂ h₃ ?_
  rw [e₂, e₃]
  have hs : skip (4253, 2597) r.sum = triples (secretOf t.parties t.f o) := by
    rw [show skip (4253, 2597) r.sum = skip (2952, 1296) (skip (1301, 1301) r.sum) by rw [skip_skip]; rfl, hT, tagRelations, skip_cat]
  have tags : TrueTags (keyTagged r.sum (secretOf t.parties t.f o)) := by
    have := (keyTagged_parts r.sum (secretOf t.parties t.f o)).2.2
    rwa [hT, sub_self, show cut (2952, 1296) (0 : Vals) = 0 from map_zero (cutL _), neg_zero] at this
  rw [hs]
  refine alike_tests (fun n ⟨f, w⟩ => ?_) (tag_true hG ok hn ho (aff_keyTagged r.sum) (blind_tagged _) tags
    ⟨nofun, fun _ => ⟨_, _, _, fun _ => rfl⟩⟩)
  exact n ⟨⟨by simpa [cat] using f.1, by simpa [cat] using f.2.1, fun c hc => by simpa [cut, hc] using f.2.2.1 c hc⟩,
    fun l => tie_holds _ _ _ W' (fun k hk => by simpa [movedValues, cat, hk] using f.2.2.2 k hk) w hS l⟩
end MoulinHelped.Live
