import MoulinMajority.Proof.LinkFindEmptyBind
import MoulinMajority.Proof.LinkFindGuessAll
import MoulinMajority.Proof.LinkFindJoin
import MoulinMajority.Proof.LinkFindMove
import MoulinMajority.Proof.LinkFindOuter
import MoulinMajority.Proof.LinkFindSliceAll
import MoulinMajority.Proof.LinkFindSoftAll
import MoulinMajority.Proof.LinkFindTotalAll
import MoulinMajority.Proof.Selection.All
import MoulinMajority.WithoutKeyFile.Proof.GateJoin
import MoulinMajority.WithoutKeyFile.Proof.GateSound
open Common Common.Hop Moulin MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.ByteBlame.Road.Empty MoulinMajority.Linking.Keep MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding
open MoulinMajority.WithoutKeyFile.Gate.Empty (WqM)
open MoulinMajority.ByteBlame.Road.Empty (oddsM_mono Out path_on)
open Common (Gains)
open Shared.Gauss.Tool
open scoped ENNReal
variable {G : Setup} {α : Type} {k : Kit G} {g : Fix'} {N : ℕ}

theorem wqM_erase {p : HubbedM G α} {Q : α → Road.St G → Prop} {z ω X} (h : Wq k g (p.via unmark) z X fun a z _ => Q a z) :
    WqM k g N p z ω X fun a z _ => Q a z := by
  induction p generalizing z ω X with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with (x | _ | x) | _ | _ | _
    exacts [⟨fun y z' r => ih _ (h.1 y z' r), fun y r => ih _ (h.2 y r)⟩, ih _ h, fun a z' u r => ih _ (h a z' u r), fun _ _ => ih _ h,
      fun y r => by obtain ⟨v, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 r; exact ih _ (h v u),
      fun y r => by obtain ⟨v, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 r; exact ih _ (h v u)]
theorem fair_blank : Fair (account (G := G) none).1 := ⟨.stop _, nofun⟩
theorem fair_level (ok : G.Ok) {y : RunSummary G} (h : Fair y) : ¬ BlameFails 1 y := by
  obtain ⟨key, p, l, missed⟩ := y
  obtain ⟨lived, h⟩ := h
  obtain ⟨h1, h2⟩ := sure G key.committee G.corrupt _ p ok (by rw [inter_comm]; exact (ok.2 _).2.1)
    (lived.life .start fun x hx => (h x hx).2.grow (subset_univ _))
  rintro (⟨-, ⟨i, hi, e⟩ | ⟨e, he, d⟩ | ⟨y, hy, e⟩ | ⟨ne, few, bad⟩⟩ | ⟨two, -⟩)
  · exact e (h1 i hi)
  · exact h2 e he d
  · exact e (h y hy).2
  swap; · omega
  have big : G.threshold key.committee ≤ #(G.members key.committee) := ((ok.2 key.committee).2.2.resolve_left ne.ne_empty).2.1
  obtain ⟨-, h1, h2⟩ := bounded G key.committee (G.corrupt ∩ G.members key.committee) ((G.corrupt ∪ missed) ∩ G.members key.committee) _ p ok ne
    (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (ok.2 _).2.1)
    (by omega) (lived.life .start fun x hx => (h x hx).2.on (h x hx).1)
  rcases bad with e | ⟨z, e⟩
  · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
  · have := h1 z; rw [e] at this; cases this
variable (F : Road.Facts) (pass : Passes)
include F pass
theorem calm_zero (paths : Paths) (ok : k.Ok) (n : ℕ) (A : CombinedAdversary G) {bad : RunSummary G → Prop} (hb : ∀ y, Fair y → ¬ bad y) :
    calm k bad (fronted k n A) ≤ 0 := by
  rw [calm, machW, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal le_rfl (Small.lazy ((Small.const 0).mono (fun g law => ?_) (by simp)))
  rw [fixed_machW, ← erased G k ok g 0]
  refine le_trans (oddsM_mono _ ?_) (soundM F pass G k g ok law 0 n A (fun y z _ => Road.Bad g (y.1.1, y.2) z ∨ Fair y.1) (fun pk x => ?_)
    (fun y _ x z r z' hz m u => u.imp_left (·.grown (F.frames G k g ok law x z r z' hz m).1)) fun _ _ => .inr fair_blank).le
  · rintro a τ ⟨⟨h1, h3, h4, h5⟩, -⟩
    exact ⟨h3, fun s u => u.elim (not_bad h1 h4 h5 s) fun u => hb _ u h1.1⟩
  · have := paths G k g ok law n pk x
    rw [← erase_top] at this
    exact wqM_erase this
theorem lowNames_of (paths : Paths) : LowNames := fun G k n M A v ok hv hM => by
  simpa only [add_zero] using lower_front ok (fair_level ok.1 fair_blank) hv hM fun _ _ =>
    calm_zero F pass paths ok n A fun _ => fair_level ok.1
theorem no_void (empty : EmptyM) (ok : k.Ok) (law : Lawful g) (n : ℕ) (A : CombinedAdversary G) : oddsM k g N (caller k n A) (fun y τ => ¬ Lost τ.1 ∧
    ∀ s, ¬ ((Road.Bad g (y.1.1, y.2) (s, τ.1.1) ∨ Empty.Out g N (s, τ.1.1) τ.2) ∨ ∀ x ∈ y.1.2.2.1, x.2.Nonempty)) = 0 :=
  soundM F pass G k g ok law N n A (fun y z ω => (Road.Bad g (y.1.1, y.2) z ∨ Empty.Out g N z ω) ∨ ∀ x ∈ y.1.2.2.1, x.2.Nonempty) (empty G k g ok law N n)
    (fun _ _ x z r z' hz m => Or.imp_left (Or.imp (·.grown (F.frames G k g ok law x z r z' hz m).1)
      (Or.imp (·.trans_le (path_on m).1.names.length_le) (Or.imp_left fun ⟨f, mf, v⟩ => ⟨f, (path_on m).1.firsts.subset mf, v⟩))))
    fun _ _ => .inr nofun
theorem calm_rare (empty : EmptyM) (ok : k.Ok) (n : ℕ) (A : CombinedAdversary G) {v : Gains} {M : ℕ} (hv : v.Bounds ByteMove.isOra (fronted k n A))
    (hM : Common.Sends ByteMove.isOra (fronted k n A) M) (small : 2 ^ 13 * (M + 2) ≤ 2 ^ 300) :
    calm k Finding.Void (fronted k n A) ≤ n / 2 ^ (22.88 : ℝ) + max 0 (v.search 3 (calls M) (1 / 2 ^ 512)) := by
  obtain ⟨-, s1, -⟩ := Linking.counts G k _ (ByteBlame.ends Finding.Void) ok (fronted k n A) v M hv hM
  set N := 2 ^ 13 * (M + 2)
  have c := counted G k ok n A
  have all := ((Small.const (n * .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8))).add (((soft G N ok.1 small).times n).add
    (guess_rare G k ok N _ (caller k n A) n fun pk => (c pk).2))).add (slices G k ok N _ _ v M small hv hM)
  rw [calm, machW, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (Small.lazy (all.mono (fun g law => ?_) ?_))
  swap
  · rw [ENNReal.ofReal_add (by positivity) (le_max_left ..)]; exact add_le_add (number n N small) le_rfl
  rw [fixed_machW, ← erased G k ok g N, ← erased G k ok g N]
  have few' : oddsM k g N (caller k n A) (fun _ τ => N < (sh τ.1.1).names.length) = 0 := by
    rw [erased G k ok g N n A fun _ τ => N < (sh τ.1).names.length]
    exact (congrArg _ (funext fun x => few k g N ok _ N _ (s1 _) (by simp))).trans (Key.avg_const ..)
  have t := (Finding.moved G k ok g N _ (caller k n A) (·.totals)).trans (Finding.totals_rare G k ok g N _ _ n fun pk => (c pk).1)
  have r := (Finding.moved G k ok g N _ (caller k n A) (·.row)).trans (Finding.rows_rare G k ok g N _ _ n (by positivity) fun pk => (c pk).2)
  have or {P₁ P₂} := oddsM_or k g N (caller k n A) (P := fun a τ => P₁ a τ ∨ P₂ a τ) (P₁ := P₁) (P₂ := P₂) fun _ _ h => h
  have left := or.trans (add_le_add t (or.trans (add_le_add r (le_refl
    (oddsM k g N (caller k n A) fun _ τ => τ.2.guess ∧ ¬ τ.1.1.2.misplaced)))))
  have right := or.trans (add_le_add (le_refl (oddsM k g N (caller k n A) fun _ τ => Collided g N τ.1.1.2.firsts))
    (or.trans (add_le_add (no_void (N := N) F pass empty ok law n A).le few'.le)))
  rw [add_zero, add_zero] at right
  refine (oddsM_or k g N _ ?_).trans (add_le_add left right)
  rintro a τ ⟨⟨h1, h3, h4, h5⟩, h6, h7⟩
  by_contra u
  simp only [not_or, not_and] at u
  obtain ⟨⟨u1, u2, u3⟩, u4, u5, u6⟩ := u
  refine u5 h3 fun s => ⟨⟨not_bad h1 h4 h5 s, ?_⟩, fun w => let ⟨x, mx, e⟩ := h1.1; e (w x mx)⟩
  rintro (w | w | w | w | w)
  exacts [u6 w, u4 w, u1 w h6 h7, u2 w h6 h7, u3 w h6]
theorem lowFinds_of (empty : EmptyM) : LowFinds := fun G k n M A v ok hv hM => by
  have r0 : 0 ≤ blameError G := by unfold blameError checkError; positivity
  rcases le_or_gt (2 ^ 13 * (M + 2)) (2 ^ 300) with small | big
  · rw [add_assoc (blameError G)]
    exact lower_front (bad := Finding.Void) ok nofun hv hM fun hv hM => calm_rare F pass empty ok n A hv hM small
  refine (chance_le_one ..).trans (le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_of_le (le_max_left ..) ?_))
  rw [le_div_iff₀ (by positivity), one_mul]
  have : (2 : ℝ) ^ 300 ≤ calls M := by exact_mod_cast big.le.trans (by unfold calls; omega)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) this 2)
  rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)
end MoulinMajority.WithoutKeyFile.Gate
