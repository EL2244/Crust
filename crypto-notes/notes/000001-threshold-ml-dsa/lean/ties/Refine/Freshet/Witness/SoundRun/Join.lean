import Refine.Freshet.Witness.SoundRun.Steps
import Refine.Freshet.Proof.Bridge.Passes
/-! # Hello, Join and the dealings in the run -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label first drawnVec used padBytes)
open Refine.Nilas.Code (value value_ok)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen numbers Expands)
open Refine.RangeKeys.Witness (zeros_len cut_zeros take_zeros drop_zeros zeros_add cut_past keyOfParty Nil nil_nil nil_zeros nil_ofFn nil_flatten
  Reach reach_pure reach_sample slice_of)
open Refine.Freshet.Prepare.Witness (one)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open Refine.RangeKeys (get_set! upto_get append_get! cut_length)
open Refine.RangeKeys.Witness (update_all)
open Refine.Freshet.Prepare.Witness (ok1 ol)
variable {l : Fin 4} {me : ℕ}

theorem gn : g0.s.n = 4 := rfl
theorem gf : g0.s.f = 1 := show Spec.Setting.f ⟨4⟩ = 1 by decide
theorem gt : g0.s.t = 3 := show Spec.Setting.t ⟨4⟩ = 3 by decide
theorem gok : g0.s.Ok := show 4 ≤ 4 ∧ 4 ≤ 128 by decide
theorem gj : g0.shownJoinLen = 5133 := by rw [Group.shownJoinLen, gn]
theorem okept : one.kept g0 = 1 := by rw [Shape.kept, gn, gf]; decide
theorem olots : one.lots g0 = 2 := by rw [Shape.lots, okept, ol]; rfl
theorem olocks : one.locksAt g0 = 68 := by simp only [Shape.locksAt, Shape.masterAt, Shape.openingsAt, olots, ol]
theorem olow : one.low g0 = 120 := by rw [Shape.low, olocks]; decide
theorem fits0 : one.Fits g0 :=
  ⟨⟨1, show keyCount ⟨4⟩ 0 1 1 = .ok 1 by rw [keyCount, if_neg (by decide)]⟩, by decide, by decide, by decide, by decide⟩
theorem parties0 : g0.s.parties = [1, 2, 3, 4] := rfl
theorem once_loud (x : Bytes) : oneTime loud x = .ok (zeros 2592, [0]) := rfl
theorem signed0 {i : ℕ} (h1 : 1 ≤ i) (h4 : i ≤ 4) (b : Bytes) {σ : Bytes} (h : σ.length ≤ 4627) : g0.m.Signed loud i b σ :=
  ⟨h1, by rw [show g0.m.keys = keys0 from rfl, keys0_length]; omega, verify_loud h⟩
theorem three (hl : l ≠ 3) : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide
/-- The number of an honest party. -/
abbrev Honest (i : ℕ) : Prop := i = 1 ∨ i = 2 ∨ i = 3
theorem among (hl : l ≠ 3) : Honest (l.val + 1) := by rcases three hl with rfl | rfl | rfl <;> simp [Honest]

def sess (me : ℕ) : Session := ⟨g0.mark, me, one, zeros 64⟩
theorem on0 : (sess me).on g0 = .ok () := if_pos rfl
def greeted0 (me : ℕ) : Greeted := ⟨g0.mark, me, zeros 64, zeros 32⟩
def joined0 (me : ℕ) : Joined := ⟨sess me, zeros 256, zeros 32, .replicate 4 (zeros 64), zeros 256⟩
theorem hello0 : hello loud g0 (l.val + 1) (zeros 64) (zeros 32) = .ok (greeted0 (l.val + 1), zeros 64) := by
  rw [hello, if_neg (by exact not_not.2 (mem_parties.2 ⟨by omega, l.isLt⟩))]
  simp only [once_loud, onceSeed, keyDig, bytes_mute "freshet/once", bytes_mute "freshet/ek"]; rfl
theorem join0 : ∃ r, (greeted0 (l.val + 1)).join loud g0 one (zeros 256) (zeros 64) (zeros 32) = .ok (joined0 (l.val + 1), r) := by
  have := l.isLt
  rw [greeted0, Greeted.join, if_neg (by exact not_or.2 ⟨not_not.2 fits0, not_not.2 (zeros_len 256)⟩),
    if_neg (by exact not_or.2 ⟨not_not.2 rfl, not_not.2 (cut_zeros (by dsimp only; omega))⟩)]
  simp only [sessionId, keyDig, bytes_mute "freshet/session", bytes_mute "freshet/kem", bytes_mute "freshet/ek", ite_self, parties0,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, zeros_add, List.map_cons, List.map_nil]
  exact ⟨_, rfl⟩

/-! ## Deal -/

/-- One flag for each other honest party. -/
def flags (me : ℕ) : Bytes := [1, 2, 3, 4].map fun i => if i = me ∨ i = 4 then 0 else 1
def rest (me : ℕ) : List ℕ := [1, 2, 3].filter (· ≠ me)
def dealReq (me : ℕ) : Bytes := flags me ++ zeros 10266
theorem rest_length (h : Honest me) : (rest me).length = 2 := by rcases h with rfl | rfl | rfl <;> rfl
theorem mem_rest {i : ℕ} : i ∈ rest me ↔ Honest i ∧ i ≠ me := by simp [rest, Honest]
theorem admit0 (h : Honest me) : (joined0 me).admit loud g0 (dealReq me) = .ok (rest me) := by
  have g : ∀ j < 4, (dealReq me)[j]! = (flags me)[j]! := fun j hj => by rw [dealReq, append_get!, if_pos (by simpa [flags] using hj)]
  have P : g0.s.parties.filter (fun l => l ≠ me ∧ (dealReq me)[l - 1]! = 1) = rest me := by
    rw [parties0, List.filter_congr (q := fun l => l ≠ me ∧ (flags me)[l - 1]! = 1) fun l hl => by rw [g _ (by simp at hl; omega)]]
    rcases h with rfl | rfl | rfl <;> decide
  have len : (dealReq me).length = 10270 := by rw [dealReq, List.length_append, zeros_len, show (flags me).length = 4 from rfl]
  rw [Joined.admit, joined0]
  simp only [on0, Bind.bind, Except.bind, show (sess me).me = me from rfl, P, rest_length h]
  rw [if_neg (not_or.2 ⟨by rw [len, gn]; norm_num, by
      rintro ⟨j, hj, c⟩
      have hj : j < 4 := hj
      rw [g j hj] at c
      interval_cases j <;> simp only [flags, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] at c <;> split at c <;>
        exact absurd c (by decide)⟩),
    if_neg (by rw [gt]; decide), if_neg (by rw [len, gn, gj]; decide), if_pos]
  · rfl
  · intro j hj
    have m := mem_rest.1 (List.getElem_mem (l := rest me) (by rw [rest_length h]; exact hj))
    rw [← getElem!_pos] at m
    rw [dealReq, cut_past (k := g0.s.n) rfl, gj, cut_zeros (by omega), keyDig, bytes_mute "freshet/ek"]
    refine ⟨cut_zeros (by omega), signed0 (by omega) (by omega) _ ?_⟩
    rw [drop_zeros, zeros_len, gn]; norm_num
/-- The keys of a dealer. -/
def keysFor (me : ℕ) : Keys := ⟨g0.s.parties.map fun _ => zeros 64, g0.s.parties.map fun l => if l ∈ rest me then zeros 1568 else [],
  g0.s.parties.map fun l => if l ∈ rest me then zeros 32 else cut (zeros 160) (32 * (l - 1)) 32⟩
theorem seal0 (parts : Bytes) : sealAll loud g0 (rest me) parts (zeros 160) = .ok (keysFor me) := by
  rw [sealAll, if_pos (by exact fun _ _ => rfl)]
  simp only [keyDig, bytes_mute "freshet/ek", ite_self]; rfl
/-- The state of round 4 after the dealings S were taken. -/
structure Took (me : ℕ) (x : Dealt) (S : List ℕ) : Prop where
  (session : x.session = sess me) (keys : x.keys = zeros 256) (lives : ∀ i < 4, x.lives[i]! = zeros 64) (me' : x.held.links.me = me)
  (low : x.held.low.length = 4) (digests : x.held.digests.length = 4) (headers : x.held.headers.length = 4)
  (heard : x.held.links.heard.length = 4) (verdicts : x.verdicts.length = 4) (rows : x.held.rows.length = 2)
  (fresh : ∀ i < 4, i + 1 ≠ me → i + 1 ∉ S → x.verdicts[i]! = 1)
  (held : ∀ i, i + 1 = me ∨ i + 1 ∈ S → x.held.low[i]!.length = 120 ∧ x.held.digests[i]! = zeros 64 ∧ x.held.headers[i]! = hd (i + 1))
  (heard' : ∀ i, i + 1 ∈ S → x.held.links.heard[i]! = true)
/-- What the dealing of party me is. -/
structure Made (me : ℕ) (z : Dealt) (out : Deal) : Prop where
  deal : (joined0 me).deal loud g0 (dealReq me) (zeros 64) (zeros 32) = .ok (z, out)
  took : Took me z []
  digests : out.front.drop (g0.headerLen + 7219) = zeros 64
  size : out.front.length = one.frontLen g0
  sealed : Sealed loud g0 (zeros 64) me (zeros 64) out.front
  parcel : ∀ i ∈ rest me, ∀ seed, out.parcels[i - 1]!.length = one.parcelLen g0 me i ∧ Named loud out.front i (zeros 64) out.parcels[i - 1]! ∧
    ∃ r, receive loud g0 one (zeros 64) me i (out.front.take g0.headerLen) out.parcels[i - 1]! seed = .ok r ∧ r.low.length = 120
theorem deals0 (h : Honest me) : ∃ z out, Made me z out := by
  obtain ⟨y, hy, y1, y2, y3, y4⟩ : ∃ y, (joined0 me).draw loud g0 (dealReq me) (zeros 64) (zeros 32) = .ok y ∧ y.joined = joined0 me ∧
      y.present = rest me ∧ y.keys = keysFor me ∧ y.dealing.digests = zeros 64 := by
    simp only [Joined.draw, admit0 h, bytes_mute "freshet/dealer", gn, Nat.reduceAdd, Nat.reduceMul, seal0, Bind.bind, Except.bind]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [Sharing.foldl_addStream _ _ _ (by exact Nat.one_pos)]
    simp only [Dealing.new, joined0, sess, ol, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Prepare.form,
      Nat.zero_lt_one, if_true, commit, show ∀ l x, loud.gq l x = (fix 64 (said l x), 0) from fun _ _ => rfl,
      said_mute (s := "freshet/commit") (by decide)]
    rfl
  have mem : me ∈ g0.s.parties := mem_parties.2 ⟨by omega, by rw [gn]; omega⟩
  have drew : Drew loud g0 y := ⟨gok, y1 ▸ mem, y1 ▸ fits0, _, _, _, y1 ▸ hy⟩
  have sh := (Sharing.drew_facts drew).1
  have lt : ∀ {α : Type} (x : α), me - 1 < (List.replicate 4 x).length := fun x => by rw [List.length_replicate]; omega
  obtain ⟨z, out, e, front, took⟩ : ∃ z out, y.«seal» loud g0 = .ok (z, out) ∧
      out.front = y.header loud g0 ++ zeros 2592 ++ zeros 4627 ++ zeros 64 ∧ Took me z [] := by
    simp only [Drawn.«seal», y1, joined0, on0, once_loud, show ∀ a b c d, loud.sign a b c d = some (zeros 4627) from fun _ _ _ _ => rfl,
      Bind.bind, Except.bind, Pure.pure, Except.pure, y4, gn, show (sess me).me = me from rfl, show (sess me).sid = zeros 64 from rfl,
      headerDig_loud]
    refine ⟨_, _, rfl, rfl, rfl, rfl, fun i hi => ?_, rfl, by simp, by simp, by simp, by simp, by simp, ?_, fun i hi c _ => ?_,
      fun i hi => ?_, nofun⟩
    · rw [show i = i + 1 - 1 from rfl, Spec.Setting.parties, upto_get _ (Nat.succ_pos i) (show i + 1 ≤ g0.s.n from hi)]
      split
      · exact cut_zeros (by omega)
      · rfl
    · simp only [coefficients, toCoefficients, List.length_map, List.length_range, (Sharing.lowBase_facts gok me).2, gf]
    · rw [get_set! _ _ _ _ (lt _), if_neg (by omega)]; interval_cases i <;> rfl
    · obtain rfl : i + 1 = me := by simpa using hi
      simp only [Nat.add_sub_cancel] at lt ⊢
      simp only [get_set! _ _ _ _ (lt _), if_true, and_self, and_true]
      have := sh.lowAt_length (i + 1)
      rwa [y1, joined0, sess, olow] at this
  have pass : ∀ i ∈ rest me, ∀ seed, _ := fun i hi seed => Sharing.passes_all loud g0 y z out i seed loud_lengths drew e (y2 ▸ hi) (by
    have := (mem_rest.1 hi).1
    rw [y3, keysFor, Spec.Setting.parties, upto_get _ (by omega) (by rw [gn]; omega), upto_get _ (by omega) (by rw [gn]; omega), if_pos hi,
      if_pos hi]; rfl)
  simp only [y1, joined0, sess] at pass
  have size : out.front.length = one.frontLen g0 := (pass _ (List.getElem_mem (show 0 < _ by rw [rest_length h]; omega)) []).1
  have dg : out.front.drop (g0.headerLen + 7219) = zeros 64 := by
    rw [front] at size ⊢
    refine List.drop_left' ?_
    simp only [List.length_append, zeros_len, Shape.frontLen, ol] at size ⊢; omega
  refine ⟨z, out, by rw [Joined.deal, hy]; exact e, took, dg, size, ⟨?_, (bytes_mute "freshet/ek" ..).symm, verify_loud ?_⟩, fun i hi seed => ?_⟩
  · rw [front, Drawn.header, Dealing.close]
    simp only [digestsDig, digests_loud, List.append_assoc]
    exact List.take_left' rfl
  · rw [cut_length]; omega
  · obtain ⟨-, a, b, c⟩ := pass i hi seed
    have := (mem_rest.1 hi).1
    rw [y3, keysFor, Spec.Setting.parties, upto_get _ (by omega) (by rw [gn]; omega)] at b
    refine ⟨a, b, _, c, ?_⟩
    have := sh.lowAt_length i
    rwa [y1, joined0, sess, olow] at this

variable [Lock] {grp : prepare.shape.Group} {L : List (String × Bytes)} {s : State trio}
theorem joins (G : Given grp L) (hl : l ≠ 3) (b : Base grp L s) (hx : X s l = .idle) :
    ∃ s', Leads s s' ∧ Base grp L s' ∧ (X s' l = .joined (joined0 (l.val + 1)) ∧ (s'.notes κ0 l).sid = zeros 64) ∧ Aside l s s' := by
  obtain ⟨p, s₁, a1, a2, a3, a4, a5, a6, a7, -⟩ := enters G b hl (c := .hello) trivial (x := .idle) trivial rfl nofun nofun
    (y := .greeted (greeted0 (l.val + 1))) (r := some (.ok ([zeros 64], none))) (by simp only [step, hello0, next]) trivial trivial trivial
    (b.fine l) (b.still l)
  have n1 : s₁.notes κ0 = s.notes κ0 := a5.trans (update_eq_self ..)
  have b1 : Base grp L s₁ := a6 (a4 ▸ b.good) (a4 ▸ b.named)
  have x1 : (s₁.hall.proc κ0 l).read = .idle := by rw [a4]; exact hx
  have at1 : s₁.hall.pool[s.hall.pool.length]? = some (l, p) := by rw [a4]; simp [Hall.leave]
  obtain ⟨lives, hv⟩ := slice_of G.wide (zeros 256) (by rw [zeros_len]; norm_num)
  have en : s₁.hall.enter Proc.read .idle .gone κ0 l (.join s.hall.pool.length lives) = p := by
    simp [Hall.enter, x1, at1, Option.filter]
  obtain ⟨r, hr⟩ := join0 (l := l)
  obtain ⟨p', s₂, c1, c2, c3, c4, c5, c6, c7, -⟩ := enters G b1 hl (c := .join s.hall.pool.length lives) trivial
    (en ▸ a3) (x := .greeted (greeted0 (l.val + 1))) (en ▸ a2) (fun _ e => by cases e; rfl) nofun (y := .joined (joined0 (l.val + 1)))
    (r := some (.ok ([r.1], stringOf g0 (l.val + 1) r.2))) (by simp only [step, hv, hr, next])
    ⟨fun κ h => absurd (Subsingleton.elim ..) h, b1.named⟩ trivial (fun h => absurd x1 h) (b1.fine l) (b1.still l)
  simp only [Hall.leave, x1, at1, Option.mem_def, Option.some.injEq, exists_eq_left', and_self, if_true, c2, Hall.put] at c4
  have pr : s₂.hall.proc κ0 = update (s₁.hall.proc κ0) l p' := by rw [c4]; simp only [update_self]
  refine ⟨s₂, a1.trans c1, c6 (pr ▸ update_all (P := Proc.Good g0) b1.good c3) ?_, ⟨by rw [X, pr, update_self, c2], ?_⟩,
    fun j hj => ⟨?_, ?_⟩, List.Subset.trans a7 c7⟩
  · rw [c4]; simp only [update_self]; exact fun x h => (Option.some.inj h).symm
  · rw [c5, update_self]; rfl
  · rw [X, pr, update_of_ne hj, a4]; rfl
  · rw [c5, update_of_ne hj, n1]

end Refine.Freshet.Whole.Trio
