import MoulinHelped.Sealed.Witness.Forks
import MoulinHelped.Sealed.Witness.Data
/-! # The network signs -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinHelped.Sessions (types pairOf share holding mine drive drive_calls startsBatch asked)
open MoulinHelped.Witness hiding honest Keys Ready Signs
open MoulinHelped.Fast.Witness (duo0 duo0_ok duo0_duo batch_data zeroPick shares_zero steer_const)
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

/-- The table of the run, with any answers P at the other points. -/
def anyTable {G : Setup} (g : Oracles) (T : Table G) (P : (x : Point G) → x.Ans) : Tables G
  | .inl z => g z
  | .inr (.streams _ a b) => T a b
  | .inr (.dither x y z i c) => table g T (.inr (.dither x y z i c))
  | .inr x => P x
theorem alike_eq {G : Setup} {g : Oracles} {T : Table G} {o} (h : Alike (table g T) o) : o = anyTable g T fun x => o (.inr x) := by
  funext z
  rcases z with z | x
  · exact h.1 z
  · cases x <;> first | rfl | exact h.2.1 .. | exact h.2.2 ..
theorem grown {G : Setup} {V α : Type} {F : Form G V} {o : Tables G} {p : Net F α} {c x c'} (e : ran o p c = (x, c')) : c.log.events <:+ c'.log.events := by
  have := grows o p c; rwa [e] at this
abbrev j₀ : Party duo0 := ⟨0, by decide⟩
theorem signers_eq (key : KeyInfo) : (task key).signers = {j₀, ⟨1, by decide⟩} := by
  show ({j ∈ univ | duo0.point j ∈ ({1, 2} : Finset ℕ)} : Finset (Party duo0)) = _; decide
attribute [local irreducible] pickOffset least
theorem whole_run : ∃ (F : Form duo0 Unit) (dec : _) (T : Table duo0) (key : KeyInfo) (N : ℕ) (rr : _) (p : ReadyBatch) (z : Request (types duo0 Unit)),
    key.committee = 0 ∧ Law.Calls startsBatch F.driver 0 ∧ F.wire.Undoes dec ∧ ∀ P early late, (∀ i ∈ early, i.val ≠ 1) → (∀ i ∈ late, i = j₀) → let o := anyTable Chain.table T P
    ∃ σ cc, (some σ, cc) ∈ (fixed o ((model F).play duo0.corrupt fun _ => network F dec key ⟨4, 0, 0, {1, 2}⟩ N rr j₀ p z early late)).support ∧
      Signed F o key ⟨4, 0, 0, {1, 2}⟩ z (some σ, cc) ∧
      FewForks F cc.log ∧ (∀ i ∈ early, Twinned cc (task key) i) ∧ ∀ i ∈ late, Repeated F cc i ∧ Refused F cc i ∧
        ∃ x rid n, .step i 0 (.inr (.give 2 x)) (.summed 0, some (task key, rid, n)) [] ∈ cc.log.events ∧ ¬ (ages cc.log i rid).Nodup := by
  obtain ⟨key, l, ⟨w, s⟩, cy, home, -, -, no, -, m, sh', line⟩ := Sessions.keys duo0_duo (by decide) ⟨j₀, by decide⟩
  have sh (i) := sh' i (notMem_empty i)
  obtain ⟨T, rr, N, κ, p, hN, calm, bare, done, hL, hpd, hpk, hpA, him, zero⟩ := batch_data Chain.table duo0_ok rfl j₀ (task_ok home) sh line
  obtain ⟨⟨W, dec, hW⟩, nar⟩ := decodes duo0 duo0_ok (by decide)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by omega⟩
  let F := form l key W
  let t := task key
  let u (j : Party duo0) := update (κ.out j (own' t T (fun _ => 0) j)) .key (cut (2944, 1280) ((s.share t j).getD 0))
  let q₀ (j) := batchQ t key (D t T (fun _ => 0) rr (n + 1 + 1)) κ.revealed j
  let z : Request (types duo0 Unit) := ⟨holding duo0 Unit F.level (pubOf s key).1 key, t.signers, [], .attempts [0]⟩
  refine ⟨F, dec, T, key, n + 1 + 1, rr, p, z, home, Law.calls_map.2 (no ▸ drive_calls startsBatch l), hW, fun P early late he hl => ?_⟩
  intro o
  have hH : ∀ y, ora o (Ora.h y) = Chain.full := fun _ => rfl
  have sg : t.signers = {j₀, ⟨1, by decide⟩} := signers_eq key
  have fair : Fair F o (fun _ => 0) (stores s key) dec key (4, {1, 2}) T rr (n + 1 + 1) := ⟨fun _ _ => rfl, rfl,
    fun _ _ _ i _ => (ditherAt_onto i (Moulin.Proof.Chain.zero_dither _)).choose_spec, fun _ _ _ => rfl, calm,
    bare, hW, fun i => (nar _ _ _ i (task_ok home) rfl).1, fun i => (nar _ _ _ i (task_ok home) rfl).2.1, fun i => admits home (sh i)⟩
  obtain ⟨th, nn, y, c₀, c₀', w₁, c₁, e₀, e₀', e₁, b₁, tw₁⟩ := before_one fair (pubOf s key) early he
  obtain ⟨x₂, c₂, e₂, b₂⟩ := before_steps fair n 1 one_ne_zero (by omega) b₁
  rw [Nat.add_comm 1 n] at b₂
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_round (u := u) (q₀ := q₀) (κ := fun _ => κ) fair (Nat.succ_ne_zero _) done (fun j => by simp only [u, share_stores]; rfl) (fun _ => rfl) b₂
  have hq : ∀ j, EveryL (Calm1L t) Served (q₀ j) := fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hk (n j) := kinds_lqQ t Chain.table univ u q₀ _ hq (fun j => Kinds.map _ (kinds_loading _ j _ _ _)) n j
  have fly (n) (hn : n < 2) (j) : ∃ s k, lq Chain.table t univ u q₀ n j = .send s k := let ⟨s, k, e, _⟩ := hL.fly n hn j (mem_univ _); ⟨s, k, e⟩
  obtain ⟨x₄, c₄, e₄, b₄⟩ := (load_round (o := o) (key := key) (n₀ := (4, {1, 2})) (u := u) (q₀ := q₀) (N := 2) (n := 0) fair.keyed hW hL (by decide) hq (spread_of (q := lq Chain.table t univ u q₀ 0) j₀ (fly 0 (by decide)) (hk 0)) b₃).1 fun j => by
    obtain ⟨s₀, k₀, e₀⟩ := fly 0 (by decide) j
    obtain ⟨s₁, k₁, e⟩ := fly 1 (by decide) j
    have ev := (lateAt_everyQ t Chain.table univ u q₀ hq 0 j).1
    have en : Each Narrow (lq Chain.table t univ u q₀ 0 j) := by
      rw [lq, lateAt, served_same _ (hq j)]; exact each_served _ (Each.bind (fair.load j _ _) fun _ => trivial)
    rw [e₀] at ev en
    have := each_served Chain.table (en.2 (lateView t univ u (lq Chain.table t univ u q₀ 0)).broadcast (lateGot t univ u (lq Chain.table t univ u q₀ 0) j))
    rw [← served_same _ (ev.2 _ _), ← lq_succ_of_fly _ _ _ _ _ e₀, e] at this
    exact ⟨s₁, k₁, e, this.1 _⟩
  obtain ⟨N₀, tj⟩ : ∃ N₀, ∀ δ j, termOf key (4, {1, 2}) u p δ j = cutL N₀ (δ j) := ⟨_, fun δ j => by
    have : depositProducts t p (update (u j) .pad (δ j)) = 0 := deposited_zero p (by rw [update_of_ne (show Output.macKeys ≠ .pad from nofun)]; exact (zero j).1)
    simp only [termOf, depositShare, update_self]
    rw [show depositProducts (whole duo0 key (4, {1, 2})) p (update (u j) .pad (δ j)) = 0 from this, smul_zero, zero_add]; rfl⟩
  have nar0 : Narrow ({} : Message duo0) := by
    have : Narrow { sum := termOf key (4, {1, 2}) u p 0 j₀ } := (nar _ _ _ j₀ (task_ok home) rfl).2.2 p _
    rwa [(tj 0 j₀).trans (map_zero _)] at this
  obtain ⟨x₅, c₅, a₅, rid, δ, hδ, e₅, p₅, ⟨at₅, s₅⟩, car₅⟩ := (load_round (o := o) (key := key) (n₀ := (4, {1, 2})) (u := u) (q₀ := q₀) (N := 2) (n := 1) fair.keyed hW hL (by decide) hq
    (spread_of (q := lq Chain.table t univ u q₀ 1) j₀ (fly 1 (by decide)) (hk 1)) b₄).2 p hpd (fun δ j => (nar _ _ _ j (task_ok home) rfl).2.2 p _) nar0
  let τ := termOf key (4, {1, 2}) u p δ
  let tm := ∑ i ∈ t.holders \ t.signers, τ i
  have whole₀ : ∑ i ∈ t.signers, τ i + tm = 0 := by
    rw [add_comm, show tm = ∑ i ∈ univ \ t.signers, τ i from rfl, sum_sdiff (subset_univ _)]
    simp only [τ, tj]; rw [← map_sum, hδ, map_zero]
  obtain ⟨sd, sd', op⟩ := car₅.opened (D := F) c₅
  obtain ⟨w₆, c₆, e₆, p₆, at₆⟩ := at₅.approve (o := o) z
  let x (j : Party duo0) : OutputShares := update (u j) .part (τ j)
  have xm (j) : additiveShares t j (x j) .macKeys = 0 := shares_zero t j (by rw [show x j .macKeys = u j .macKeys from update_of_ne (show Output.macKeys ≠ .part from nofun) ..]; exact (zero j).1)
  have xp (j) : additiveShares t j (x j) .part = τ j := (if_pos rfl).trans (update_self ..)
  have xn (j) : additiveShares t j (x j) (.nonce 0) = 0 := shares_zero t j (by rw [show x j (.nonce 0) = u j (.nonce 0) from update_of_ne (show Output.nonce 0 ≠ .part from nofun) ..]; exact (zero j).2)
  choose mu emu using fun j => asked_first (t := t) (i := j) (ora o) p []
  choose a₀ b₀ hb hp h1 ow ht res using fun j => (s₅ j).2
  have rd (j) : ready (a₅ j).memory = true := by simp [ready, hp, res]
  have : Nonempty (Proc duo0) := ⟨a₅ j₀⟩
  choose! b₇ eb₇ fb₇ using fun i (v : i ∈ t.signers) => take_fast (F := F) (o := o) (l := (stores s key i).1) (ar := [z]) (r := z) (x := x i) (p := p) fair.keyed
    (s₅ i).1.th (s₅ i).1.task (s₅ i).1.live (depth_pos (hb i)) (b := b₀ i) (by simp [pool, hp, res]) (ow i) (ht i) v (.head _) rfl
    ⟨h1 i, by
      rw [hpk]; refine congrArg (holding duo0 Unit F.level · key) ?_
      simp only [stores, pubOf, mine, List.map_map]; refine List.map_congr_left fun y _ => ?_; dsimp only [Function.comp]; split_ifs <;> rfl,
      rfl, nofun, by decide, by simp, fun τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact him⟩ (emu i)
  obtain ⟨c₇, e₇, p₇, at₇, -⟩ := at₆.toSome o t.signers (fun _ => .fast 0 z) _ b₇ eb₇ (fun i v => ⟨(fb₇ i v).1.1, (fb₇ i v).1.2.2.1⟩)
    fun i v => refuses_fast (by rw [(s₅ i).1.task]; exact v)
  have gath {f : Outgoing duo0 OutputShares} {w : Party duo0 → Word duo0} {g : Party duo0 → Vals} (hw : ∀ i ∈ t.signers, (w i).sum = g i) :
      gathered t tm f w = ∑ i ∈ t.signers, g i + (f.body (Pi.single .part tm)).sum := by rw [gathered, sum_congr rfl hw]
  have pads {m : Party duo0 → Vals} {y : Vals} (v) (h : ∑ i ∈ t.signers, m i + y = 0) : ∑ i ∈ t.signers, (m i + padAt o (fun _ => 0) v t.signers i) + y = 0 := by
    rw [sum_add_distrib, pads_cancel, add_zero, h]
  have cr (l n x) : cut (n.1 * l.length, n.2 * l.length) (Brief.rows l n x) = Brief.rows l n x := by rw [Brief.rows, cut_cut, min_self, min_self]
  generalize hw₇ : (fun i => if i ∈ t.signers then _ else Word.nothing) = w₇ at e₇
  have y₁ : gathered t tm (sentW p.A [0] (p.on [0])) w₇ = 0 := by
    have b : ((sentW (G := duo0) p.A [0] (p.on [0])).body (Pi.single .part tm)).sum = 0 := Fast.Witness.sentW_zero (G := duo0) _ _ _ _ fun _ _ => by simp
    refine (gath fun i v => by rw [← hw₇]; simp only [if_pos v, Word.sum]; rfl).trans (sum_true (pads _ ?_) (by rw [b]; exact cut_zero _))
    rw [b, add_zero]
    exact sum_eq_zero fun i _ => Fast.Witness.sentW_zero (G := duo0) _ _ _ _ fun τ hτ => by rw [List.mem_singleton.1 hτ]; exact xn i
  have v₀ : j₀ ∈ t.signers := by rw [sg]; exact mem_insert_self ..
  obtain ⟨c₇', tw₇, e₇', p₇', at₇', free, rep⟩ : ∃ c' tw, ran o (probe F t tm 3 late (.send (sentW p.A [0] (p.on [0])) fun r _ => shortGv t j₀ p [0] (mu j₀) r.sum, w₇)) c₇ = ((), c') ∧
      c'.log.pub = c₇.log.pub ∧ At c' (stores s key) [z] t (fun i => if i ∈ t.signers then { b₇ i with age := (a₅ i).age + 1 } else a₅ i) tw ∧ tw j₀ 2 = none ∧
      ∀ i ∈ late, ∃ b ∈ tw i 3, ∃ y ∈ b.memory.phases 1, y.log.length = 2 ∧ y.wait.isSome := by
    obtain _ | i := late
    · exact ⟨c₇, _, rfl, rfl, at₇, rfl, nofun⟩
    obtain rfl := hl i rfl
    obtain ⟨b, eb, fl, br⟩ := take_sum (F := F) (o := o) (l := (stores s key j₀).1) (ar := [z]) (y := gathered t tm (sentW p.A [0] (p.on [0])) w₇ + ofQ 1) fair.keyed
      ((fb₇ j₀ v₀).1.aged ((a₅ j₀).age + 1)) rfl (asked_second hH p _ _) rfl (fun h => by cases h)
    obtain ⟨c', e, p', a', -⟩ := probe_ran at₇ (k₀ := fun r _ => shortGv t j₀ p [0] (mu j₀) r.sum) (i := j₀) (q := 3) (by decide) (by decide) rfl (by simp only [if_pos v₀]; exact eb) fl.1 fl.2.2.1 (by simp only [if_pos v₀]; exact br)
    obtain ⟨-, -, -, -, -, -, y, hy, wt, -, ln, -⟩ := fl
    exact ⟨c', _, e, p', a', by simp, by rintro _ ⟨⟩; rw [update_self, update_self]; exact ⟨_, rfl, y, hy, ln, by rw [wt]; rfl⟩⟩
  obtain ⟨w₈, c₈, a₈, v₈, e₈, p₈, at₈, f₈, o₈, -⟩ := onward_ran (t := t) (term := tm) (f₀ := sentW p.A [0] (p.on [0])) (k₀ := fun r _ => shortGv t j₀ p [0] (mu j₀) r.sum)
    (w := w₇) fair.keyed at₇' (fun i (v : i ∈ t.signers) => by rw [if_pos v]; exact (fb₇ i v).1.aged _) (fun i (v : i ∉ t.signers) => by rw [if_neg v]; exact ⟨h1 i, rd i⟩)
    (fun _ => rfl) (f' := fun _ => sentGv t p.maskedKey zeroPick [0] [0] _) (fun _ => rfl) (fun i => asked_second hH p _ _) (fun _ _ h => by cases h) (asked_second hH p _ _)
  rw [y₁] at e₈
  have c₂ : cut (sizeOf t [0] (.testValue zeroPick)) (gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈) = gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈ := by
    rw [gath fun i v => (f₈ i v).2]; exact cut_gathered _ (cr [0] (1, 8) _)
  obtain ⟨w₉, c₉, a₉, v₉, e₉, p₉, at₉, f₉, o₉, -⟩ := onward_ran (t := t) (term := tm) (f₀ := sentGv t p.maskedKey zeroPick [0] [0] 0) (k₀ := fun r _ => shortAcc t j₀ zeroPick [0] r.sum)
    (w := w₈) fair.keyed at₈ (fun i v => (f₈ i v).1) o₈ (s := .testValue zeroPick) (fun _ => rfl)
    (f' := fun i => sentAcc t i zeroPick [0] (gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈))
    (k' := fun i r _ => shortShut t i zeroPick [0] (gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈) r.sum) (fun _ => rfl) (fun i => by rw [c₂]; rfl) (fun _ _ h => by cases h) rfl
  generalize gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈ = rx at e₉ f₉
  have m₃ : ∑ i ∈ t.signers, (((sentAcc t i zeroPick [0] rx).body (additiveShares t i (x i))).sum + padAt o (fun _ => 0) v₉ t.signers i) +
      ((sentAcc t j₀ zeroPick [0] rx).body (Pi.single .part tm)).sum = 0 := pads _ (by
    simp only [fun i => acc_part (t := t) (i := i) j₀ zeroPick [0] rx (xm i), xp]; exact parts_cancel (lin_sentAcc t j₀ zeroPick [0] rx) whole₀)
  have g₃ := gath (f := sentAcc t j₀ zeroPick [0] rx) fun i v => (f₉ i v).2
  have pass (i) (v : i ∈ t.signers) (k) (own : Owns t.signers (sizeOf t [0] (.accept (gvOf [0] rx))) i k) :
      (cut (sizeOf t [0] (.accept (gvOf [0] rx))) (gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉) k).2 +
        ((((sentAcc t i zeroPick [0] rx).body (additiveShares t i (x i))).sum + padAt o (fun _ => 0) v₉ t.signers i) k).2 = 0 := by
    rw [g₃]; exact verdict_true m₃ v k own
  have c₃' : cut (sizeOf t [0] (.accept (gvOf [0] rx))) (gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉) = gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉ := by
    rw [g₃]; exact cut_gathered _ (cr [0] (4, 8 * #t.signers) _)
  obtain ⟨c₉', tw, e₉', p₉', at₉', pr⟩ : ∃ c' tw, ran o (probe F t tm 2 late (.send (sentAcc t j₀ zeroPick [0] rx) fun r _ => shortShut t j₀ zeroPick [0] rx r.sum, w₉)) c₉ = ((), c') ∧
      c'.log.pub = c₉.log.pub ∧ At c' (stores s key) [z] t a₉ tw ∧
      ∀ i ∈ late, tw i 3 = tw₇ i 3 ∧ (∃ b ∈ tw i 2, ∃ y ∈ b.memory.phases 1, y.log.length = 3 ∧ y.wait = none) ∧ (a₉ i).age ∈ ages c'.log i (a₉ i).rid ∧
        ∃ y, .step i 0 (.inr (.give 2 y)) (.summed 0, some (t, (a₉ i).rid, (a₉ i).age)) [] ∈ c'.log.events := by
    obtain _ | i := late
    · exact ⟨c₉, _, rfl, rfl, at₉, nofun⟩
    obtain rfl := hl i rfl
    have v : j₀ ∈ t.signers := by rw [sg]; exact mem_insert_self ..
    have lt : (t.signers.sort (· ≤ ·)).idxOf j₀ < #t.signers := by
      rw [← length_sort (· ≤ ·)]; exact List.idxOf_lt_length_iff.2 ((mem_sort _).2 v)
    have own : Owns t.signers (sizeOf t [0] (.accept (gvOf [0] rx))) j₀ ((t.signers.sort (· ≤ ·)).idxOf j₀) := ⟨by show _ < 8 * #t.signers * 1; omega, Nat.mod_eq_of_lt lt⟩
    obtain ⟨b, eb, bt, bd, br, u⟩ := take_false (F := F) (o := o) (l := (stores s key j₀).1) (ar := [z]) (y := gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉ + ofQ 1)
      fair.keyed (f₉ j₀ v).1 rfl rfl own (by
        have z := pass j₀ v _ own
        simp only [MoulinMajority.cut, show (sentAcc t j₀ zeroPick [0] rx).step = .accept (gvOf [0] rx) from rfl, if_pos own.1, Pi.add_apply, Prod.snd_add, ofQ, Pi.one_apply] at z ⊢
        rw [add_right_comm, z, zero_add]; exact one_ne_zero)
    obtain ⟨c', e, p', a', u'⟩ := probe_ran at₉ (k₀ := fun r _ => shortShut t j₀ zeroPick [0] rx r.sum) (i := j₀) (q := 2) (by decide) le_rfl free eb bt bd br
    exact ⟨c', _, e, p', a', by rintro _ ⟨⟩; exact ⟨by simp, by rw [update_self, update_self]; exact ⟨_, rfl, u⟩, u'⟩⟩
  obtain ⟨wc, cc, ac, vc, ec, pc, atc, fc, oc, ag⟩ := onward_ran (t := t) (term := tm) (f₀ := sentAcc t j₀ zeroPick [0] rx) (k₀ := fun r _ => shortShut t j₀ zeroPick [0] rx r.sum)
    (w := w₉) fair.keyed at₉' (fun i v => (f₉ i v).1) o₉ (s := .accept (gvOf [0] rx)) (fun _ => rfl)
    (f' := fun i => sentShut t i zeroPick [0] rx (gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉)) (k' := fun _ _ _ => .fail) (fun _ => rfl)
    (fun i => by rw [c₃']; rfl) (fun i v _ => pass i v) rfl
  generalize gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉ = ry at ec fc
  have y₄ : gathered t tm (sentShut t j₀ zeroPick [0] rx ry) wc = 0 := by
    refine (gath fun i v => (fc i v).2).trans (sum_true (pads _ ?_) (cr [0] (1280, 0) _))
    simp only [fun i => shut_part (t := t) (i := i) rx ry (xm i) (xn i), xp]
    rw [shut_part (x := Pi.single .part tm) rx ry (by simp) (by simp), Pi.single_eq_same]
    exact parts_cancel (Lin.rows [0] (1280, 0) (lin_shutter t [0] ry)) whole₀
  have pub : cc.log.pub = pubOf s key := pc.trans (p₉'.trans (p₉.trans (p₈.trans (p₇'.trans (p₇.trans (p₆.trans p₅))))))
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least t.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least t.row 0 (enc' 14 0) 0))
  have fin : eval (ora o) (finish t key [] tm 0 (.send (sentShut t j₀ zeroPick [0] rx ry) fun _ _ => .fail, wc)) = some σ := by
    unfold finish
    simp only [eval_bind, eval_pure, y₄, steer_const (ora o) hH, Option.map_some]
    refine congrArg (fun v => some (Correct.assemble _ _ _ v)) (funext fun k => ?_)
    simp only [Pi.add_apply, Pi.zero_apply, Prod.fst_zero, ZMod.val_zero, Nat.cast_zero, zero_add]; rfl
  have all : ran o (network F dec key ⟨4, 0, 0, {1, 2}⟩ (n + 1 + 1) rr j₀ p z early late) ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩ = (some σ, cc) := by
    refine (ran_then o e₀).trans ((ran_then o e₀').trans ((ran_then o e₁).trans ?_))
    rw [Nat.add_sub_cancel, relays_succ, Nat.add_comm 1 n]
    refine (ran_then o ((ran_then o e₂).trans e₃)).trans ((ran_then o ((ran_then o e₄).trans e₅)).trans ((ran_then o (ran_each o op)).trans ?_))
    have e : ∑ i ∈ t.holders \ t.signers, (if i ∈ t.signers then ({} : Message duo0) else { sum := τ i }).sum = tm :=
      sum_congr rfl fun i v => by rw [if_neg (mem_sdiff.1 v).2]
    dsimp only
    rw [show ∑ i ∈ _, _ = tm from e]
    refine (ran_then o e₆).trans ((ran_then o ((ran_lift o ..).trans (congrArg (·, c₆) (emu j₀)))).trans ((ran_then o e₇).trans
      ((ran_then o e₇').trans ((ran_then o e₈).trans ((ran_then o e₉).trans ((ran_then o e₉').trans ((ran_then o ec).trans ?_)))))))
    exact (ran_lift o ..).trans (congrArg (·, cc) fin)
  have mk : key ∈ (pubOf s key).1 := by
    obtain ⟨v, hv⟩ := sh j₀
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp⟩, rfl⟩
  have hon (h c) : (model F).Honest cc.log h c := ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, v, _⟩ => atc.clean i v⟩
  have some' {P} (a : (model F).Enough cc.log z.share P) : ∃ c, P c := by
    by_contra v
    exact absurd (le_trans a (card_le_card (t := ∅) fun c m => (mem_filter.1 m).2.elim (fun u => (v ⟨c, u⟩).elim) fun u => (u (hon _ c)).elim)) (by show ¬ 2 ≤ 0; decide)
  have stays {strict new} (a : (model F).Agreed cc.log strict z.share new) : False := by
    obtain ⟨aux, a⟩ := a
    obtain ⟨c, i, -, run, _, _, m⟩ : ∃ c, cc.log.Party c fun i => ∃ run, cc.log.Started i run (.reshare z.share new aux) := by
      cases strict
      exacts [let ⟨c, _, u⟩ := a; ⟨c, u⟩, some' a]
    obtain ⟨_, e⟩ := (atc.mute _ _ _ _ _ m).2 _ rfl; cases e
  have prot (strict) : (model F).Protects cc.log strict z.share := by
    refine ⟨.inl ⟨key, pub ▸ mk, by rw [pub], fun k v _ => ?_⟩, fun h v => ?_⟩
    · rw [pub] at v ⊢
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 v
      rw [show y.2.1 = key from of_decide_eq_true (List.mem_filter.1 my).2]
      exact ⟨rfl, Nat.le_add_right ..⟩
    obtain rfl : h = z.share := by
      induction v with
      | first => rfl
      | next _ a ih => subst ih; exact (stays a).elim
    have e : {c ∈ z.share.com.parties | ¬ (model F).Honest cc.log z.share c} = ∅ := filter_eq_empty_iff.2 fun c _ v => v (hon _ c)
    exact ⟨by rw [e]; show 0 < 2; decide, by rw [e]; exact Nat.zero_le _⟩
  have valid (level msg) : fixed o ((model F).valid cc.log level ⟨z.share, msg, σ⟩) = .pure True := by
    have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) msg σ) = .pure True := More.accepted_zero key _ msg _ fun _ => rfl
    show fixed o ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [fixed_bind, Sessions.fixed_through _ Chain.table o fun _ => rfl]
    erw [acc]
    rw [PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, prot _⟩)
  have budget := atc.budget (g := ⟨1, by decide⟩) (by rw [sg]; simp) rfl
  have done' (i) : ∃ a ∈ (cc.state i).2.procs 0, ready a.memory := ⟨ac i, (atc.state i).2.2, by
    by_cases v : i ∈ t.signers
    exacts [(fc i v).1.2.2.2.1, (oc i v).2]⟩
  have rel (i) (v : i ∈ t.signers) : Released F cc i := let ⟨_, _, _, _, _, _, b, hb, _, _, ln, _⟩ := (fc i v).1; ⟨ac i, (atc.state i).2.2, b, hb, ln⟩
  refine ⟨σ, cc, all ▸ play_mem o rfl (z := (w, s)) m _, ⟨σ, rfl, budget, pub ▸ mk, done', rel, rfl, by rw [pub], valid 4 _⟩,
    fun _ _ _ _ t' rid _ _ v => ?_, fun i v => (tw₁ i v).later ?_, fun i v => ?_⟩
  · obtain rfl := atc.marks _ _ _ _ _ _ _ _ v
    have : {j ∈ t.signers \ duo0.corrupt | ¬ (ages cc.log j rid).Nodup} ⊆ {j₀} := fun j u => by
      obtain ⟨u, u'⟩ := mem_filter.1 u
      have := (mem_sdiff.1 u).1
      rw [sg, mem_insert, mem_singleton] at this
      exact this.elim (mem_singleton.2 ·) fun e => (u' (atc.line j (by rw [e]) rid).1).elim
    have := card_le_card this
    rw [show t.signers ∩ duo0.corrupt = ∅ from inter_empty _, show duo0.threshold t.committee = 2 from (congrArg duo0.threshold home).trans rfl]
    simp only [card_singleton, card_empty] at this ⊢; omega
  · exact (grown e₂).trans ((grown e₃).trans ((grown e₄).trans ((grown e₅).trans ((grown e₆).trans ((grown e₇).trans ((grown e₇').trans ((grown e₈).trans
      ((grown e₉).trans ((grown e₉').trans (grown ec))))))))))
  · obtain ⟨same, ⟨b, hb, u⟩, old, _, ev⟩ := pr i v
    obtain ⟨b', hb', u'⟩ := rep i v
    refine ⟨⟨b', (atc.spare i 3 (by decide)).trans (same.trans hb'), u'⟩, ⟨b, (atc.spare i 2 le_rfl).trans hb, u⟩, _, _, _, (grown ec).subset ev, ?_⟩
    rw [ag i (by rw [hl i v, sg]; exact mem_insert_self ..)]
    exact fun d => (List.nodup_cons.1 d).1 old
theorem helper (key : KeyInfo) : (⟨2, by decide⟩ : Party duo0) ∈ (task key).holders \ (task key).signers :=
  mem_sdiff.2 ⟨mem_univ _, by rw [signers_eq]; decide⟩
theorem signs : Signs := by
  obtain ⟨F, dec, T, key, N, rr, p, z, -, q, hW, h⟩ := whole_run
  refine ⟨duo0, F, dec, table Chain.table T, key, _, N, rr, j₀, p, z, duo0_ok, rfl, q, hW, ⟨_, helper key⟩, fun o a => ?_⟩
  obtain ⟨σ, cc, m, u, -⟩ := h (fun x => o (.inr x)) none none nofun nofun
  rw [← alike_eq a] at m u
  exact ⟨_, m, u⟩
theorem signs_beside : SignsBesideCopies := by
  obtain ⟨F, dec, T, key, N, rr, p, z, home, q, hW, h⟩ := whole_run
  refine ⟨duo0, F, dec, table Chain.table T, key, _, N, rr, j₀, p, z, _, j₀, duo0_ok, rfl, q, hW, by rw [home]; rfl, helper key,
    by rw [show Task.signers _ = _ from signers_eq key]; exact mem_insert_self .., fun o a => ?_⟩
  obtain ⟨σ, cc, m, u, few, v, v'⟩ := h (fun x => o (.inr x)) (some ⟨2, by decide⟩) (some j₀) (by rintro _ ⟨⟩; decide) (by rintro _ ⟨⟩; rfl)
  rw [← alike_eq a] at m u
  obtain ⟨y, rid, n, e, v⟩ := v _ rfl
  obtain ⟨r', r, x, rid', n', e', v'⟩ := v' _ rfl
  exact ⟨_, m, u, few, r', r, ⟨y, rid, n, e, fun g => v g.2⟩, x, rid', n', e', fun g => v' g.2⟩
end MoulinHelped.Sealed.Seen
