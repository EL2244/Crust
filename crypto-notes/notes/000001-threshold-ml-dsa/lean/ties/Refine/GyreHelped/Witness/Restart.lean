import Refine.GyreHelped.Proof.Once
import Refine.GyreHelped.Witness
/-! # What the count gives, and what it does not -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

def zero32 : Bytes := List.replicate 32 0
def under (v : Bytes) : Request := { asked with nonces := [v, List.replicate 64 1] }
def ridZero : Bytes := List.replicate 64 0
def shownZero : Bytes := shownBytes (g := 1) (k := 1) fun _ _ => (false, 0)
def keyZero (a : Rho × Mat) : HolderKey (least a) := ⟨0, 0, 0, 0, fun _ => zero32, fun _ => zero32⟩

/-- A take of group 0, lane 0 of one batch under the nonce v. -/
theorem take_under (O : Oracles) (a : Rho × Mat) (v : Bytes) (hv : v.length = 64) : ∃ b : Slice U8, Small b.val ∧
    (∀ h c, Signer.input O (⟨keyZero a, [v], h, c⟩ : Signer (least a)) (.take b) =
      some (label "label", [(least a).kid, ridZero, (under v).bytes, shownZero])) ∧
    ∀ live, v ∈ live → ∃ x : Attempt (least a), accept O (keyZero a) live (bytes b.val) = (.ok [x], live.erase v) ∧
      x.id = (labelOf O (least a) ridZero (under v) shownZero, 0, 0) := by
  let P := least a
  let y : HolderKey P := keyZero a
  let r := under v
  have fits : r.Fits := by simp [r, under, asked, Request.Fits, hv]
  have rules : r.Rules P := asked_rules _
  let lane : Fin r.groups.length → Fin P.k → Lane := fun _ _ => (false, 0)
  have ls : (shownBytes lane).length = r.groups.length * P.k * 3073 :=
    (flatMap_ofFn_length (flatMap_ofFn_length lane_length) lane).trans (by simp [r, under, asked])
  let given := xorAll ((r.A P).map fun a => mac O (y.helper a) a y.me (labelOf O P ridZero r (shownBytes lane)))
  have lg : given.length = 32 := by
    have eA : r.A P = List.finRange 3 := rfl
    simp [given, eA, xorAll, List.finRange_succ, mac]
  let t : {x : Request × Bytes × Bytes × Bytes // x.1.Fits ∧ x.2.1.length = 64 ∧
      x.2.2.1.length = x.1.groups.length * P.k * 3073 ∧ x.2.2.2.length = 32} := ⟨(r, ridZero, shownBytes lane, given), fits, rfl, ls, lg⟩
  have small : Small (takeBytes P.k t) := by
    simp only [Small, takeBytes, t, List.length_append, ls, lg, Request.bytes, wire_length]
    simp [r, under, asked, ridZero, hv, show P.k = 1 from rfl]
  obtain ⟨b, hb⟩ := exists_slice small
  have rd : read (takeBytes P.k) (bytes b.val) = some t := hb ▸ read_enc fun _ e => take_injective _ e
  have me : y.me ∈ r.S P := (by decide : (0 : Fin 2) ∈ List.finRange 2)
  have nonce : r.nonces.getD ((r.S P).idxOf y.me) [] = v := rfl
  have acc (live) (h : v ∈ live) : ∃ x : Attempt P, @accept O P y live (bytes b.val) = (.ok [x], live.erase v) ∧
      x.id = (labelOf O P ridZero r shownZero, 0, 0) := by
    unfold accept
    simp only [rd, t, rules, me, and_self, not_true, if_false, read_enc fun _ e => shown_injective _ _ e, nonce]
    rw [if_neg (not_not.2 h), if_neg (not_not.2 rfl)]
    exact ⟨_, rfl, rfl⟩
  refine ⟨b, by rwa [Small, ← bytes_length, hb], fun h c => ?_, acc⟩
  obtain ⟨x, e, -⟩ := acc [v] List.mem_cons_self
  simp only [Signer.input, Signer.take]
  rw [show accept O (keyZero a) [v] (bytes b.val) = _ from e, show read (takeBytes (least a).k) (bytes b.val) = _ from rd]; rfl

/-- **The claim `Once` has content, and it needs the count.** At any count `n` but the last, a nonce and a hand-off store a name with no clash, and
the signer then shows `n + 1`. The run depends on the key, the count and the calls alone, so a second signer that resumes at `n`
stores the same name again. -/
theorem restart [Wide] (O : Oracles) (n : U64) (hn : n.val + 1 < 2 ^ 64) :
    ∃ (P : Setting) (p : key.Public) (k : key.HolderKey) (y : HolderKey P) (calls : List Call),
    let s : Signer P := ⟨y, [], [], n.val⟩
    IsPublic p P ∧ IsHolderKey k y ∧ (∀ c ∈ calls, c.Fits) ∧ s.Room O calls ∧ ¬ Clashes O (s.inputs O calls ++ s.inputs O calls) ∧
    ∃ x out, (do let x ← sign.Signer.resume k n; @play O.ext p x calls) = ok (x, out) ∧ x.issued.val = n.val + 1 ∧
      ¬ (out.1 ++ out.1).Nodup := by
  obtain ⟨rho, A, hA⟩ := expands
  let P := least (rho, Fips204.toMat A)
  obtain ⟨p, hp⟩ := exists_public P rfl ⟨A, hA, rfl⟩
  let y : HolderKey P := keyZero _
  obtain ⟨k, hk⟩ := exists_holderKey y (fun _ => rfl) fun _ => rfl
  obtain ⟨seed, hs⟩ := exists_array 32#usize (b := zero32) rfl
  let s : Signer P := ⟨y, [], [], n.val⟩
  let v := (s.nonce O zero32).1
  obtain ⟨b, sb, inp, acc⟩ := take_under O (rho, Fips204.toMat A) v (by simp [v, Signer.nonce])
  obtain ⟨a, one, -⟩ := acc [v] (by simp)
  have below := nonce_below (O := O) (s := s) hn seed
  have st1 : s.step O (.nonce seed) = ⟨y, [v], [], n.val + 1⟩ := by rw [below.1, hs]; rfl
  have st2 : Signer.step O (⟨y, [v], [], n.val + 1⟩ : Signer P) (.take b) = ⟨y, [v].erase v, [(a, .held)], n.val + 1⟩ := by
    simp only [Signer.step, Signer.take]
    rw [show accept O y [v] (bytes b.val) = _ from one]; rfl
  have fit : ∀ c ∈ [Call.nonce seed, .take b], c.Fits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, sb⟩
  have room : s.Room O [.nonce seed, .take b] := by
    simp only [Signer.Room, st1]; simp [Small, s]
  refine ⟨P, p, k, y, [.nonce seed, .take b], hp, hk, fit, room, ?_, ?_⟩
  · have ne : label "signer-nonce" ≠ label "label" := by decide
    rintro ⟨x, hx, w, hw, e, d, -⟩
    simp only [Signer.inputs, show Signer.step O ⟨y, [], [], n.val⟩ (.nonce seed) = _ from st1,
      show Signer.input O (⟨y, [v], [], n.val + 1⟩ : Signer P) (.take b) = _ from inp _ _, Option.toList_some, List.append_nil, List.mem_append, List.mem_singleton, or_self] at hx hw
    simp only [show Signer.input O ⟨y, [], [], n.val⟩ (.nonce seed) = _ from below.2, Option.toList_some, List.mem_singleton] at hx hw
    rcases hx with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [d rfl, ne e, ne e.symm, d rfl]
  · have run : (do let x ← sign.Signer.resume k n; @play O.ext p x [.nonce seed, .take b]) ⦃ x out =>
        x.issued.val = n.val + 1 ∧ out.1.map plainOf = [a.id.plain] ⦄ := by
      refine WP.spec_bind (((@signs _ O.ext O P p (plays_ext O) hp).1 k y hk).2 n) fun x hx => ?_
      refine WP.spec_mono (@play_spec O P _ O.ext p (plays_ext O) hp _ _ _ hx fit room) fun r h => ⟨?_, h.2.1.trans ?_⟩
      · have := h.1.issued
        simp only [List.foldl_cons, List.foldl_nil, show Signer.step O ⟨y, [], [], n.val⟩ (.nonce seed) = _ from st1, st2] at this
        exact this
      · simp only [Signer.stored, Signer.added, show Signer.step O ⟨y, [], [], n.val⟩ (.nonce seed) = _ from st1, st2]; rfl
    obtain ⟨⟨x, out⟩, e, h1, h⟩ := WP.spec_imp_exists run
    obtain ⟨m, t, -⟩ := List.map_eq_singleton_iff.1 h
    exact ⟨x, out, e, h1, by simp [show out.1 = _ from t]⟩

/-- One batch, one group, one lane and one public part, taken twice under two nonces, across a restart: the code stores two names. -/
theorem two_takes [Wide] (O : Oracles) : ∃ (P : Setting) (p : key.Public) (k : key.HolderKey) (y : HolderKey P) (seed : Array U8 32#usize)
    (b₁ b₂ : Slice U8),
    let v (c : ℕ) : Bytes := ofFn (O.digest (label "signer-nonce") [zero32, le 4 0, zero32, le 8 c])
    let calls := [Call.nonce seed, .take b₁, .restart 0#u64, .nonce seed, .take b₂]
    let s : Signer P := ⟨y, [], [], 0⟩
    IsPublic p P ∧ IsHolderKey k y ∧ (∀ c ∈ calls, c.Fits) ∧ s.Room O calls ∧
    s.inputs O calls = [(label "signer-nonce", [zero32, le 4 0, zero32, le 8 0]), (label "label", [P.kid, ridZero, (under (v 0)).bytes, shownZero]),
      (label "signer-nonce", [zero32, le 4 0, zero32, le 8 1]), (label "label", [P.kid, ridZero, (under (v 1)).bytes, shownZero])] ∧
    ∃ x out, (do let x ← sign.Signer.resume k 0#u64; @play O.ext p x calls) = ok (x, out) ∧
      out.1.map plainOf = [(ofFn (labelOf O P ridZero (under (v 0)) shownZero), 0, 0), (ofFn (labelOf O P ridZero (under (v 1)) shownZero), 0, 0)] := by
  obtain ⟨rho, A, hA⟩ := expands
  let P := least (rho, Fips204.toMat A)
  obtain ⟨p, hp⟩ := exists_public P rfl ⟨A, hA, rfl⟩
  let y : HolderKey P := keyZero _
  obtain ⟨k, hk⟩ := exists_holderKey y (fun _ => rfl) fun _ => rfl
  obtain ⟨seed, hs⟩ := exists_array 32#usize (b := zero32) rfl
  let v (c : ℕ) : Bytes := ofFn (O.digest (label "signer-nonce") [zero32, le 4 0, zero32, le 8 c])
  obtain ⟨b₁, sb₁, inp₁, acc₁⟩ := take_under O (rho, Fips204.toMat A) (v 0) (by simp [v])
  obtain ⟨b₂, sb₂, inp₂, acc₂⟩ := take_under O (rho, Fips204.toMat A) (v 1) (by simp [v])
  obtain ⟨a₁, one₁, id₁⟩ := acc₁ [v 0] (by simp)
  obtain ⟨a₂, one₂, id₂⟩ := acc₂ [v 1] (by simp)
  have at0 := nonce_below (O := O) (s := (⟨y, [], [], 0⟩ : Signer P)) (by norm_num) seed
  have at1 := nonce_below (O := O) (s := (⟨y, [], [], 1⟩ : Signer P)) (by norm_num) seed
  have st0 : Signer.step O (⟨y, [], [], 0⟩ : Signer P) (.nonce seed) = ⟨y, [v 0], [], 0 + 1⟩ := by rw [at0.1, hs]; rfl
  have st1 : Signer.step O (⟨y, [], [], 1⟩ : Signer P) (.nonce seed) = ⟨y, [v 1], [], 1 + 1⟩ := by rw [at1.1, hs]; rfl
  have st2 : Signer.step O (⟨y, [v 0], [], 0 + 1⟩ : Signer P) (.take b₁) = ⟨y, [v 0].erase (v 0), [(a₁, .held)], 1⟩ := by
    simp only [Signer.step, Signer.take]
    rw [show accept O y [v 0] (bytes b₁.val) = _ from one₁]; rfl
  have st3 (l h) : Signer.step O (⟨y, l, h, 1⟩ : Signer P) (.restart 0#u64) = ⟨y, [], [], 1⟩ := rfl
  have st5 : Signer.step O (⟨y, [v 1], [], 1 + 1⟩ : Signer P) (.take b₂) = ⟨y, [v 1].erase (v 1), [(a₂, .held)], 2⟩ := by
    simp only [Signer.step, Signer.take]
    rw [show accept O y [v 1] (bytes b₂.val) = _ from one₂]; rfl
  have fit : ∀ c ∈ [Call.nonce seed, .take b₁, .restart 0#u64, .nonce seed, .take b₂], c.Fits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, sb₁, trivial, trivial, sb₂⟩
  have room : Signer.Room O (⟨y, [], [], 0⟩ : Signer P) [.nonce seed, .take b₁, .restart 0#u64, .nonce seed, .take b₂] := by
    simp only [Signer.Room, st0, st1, st2, st3]; simp [Small]
  refine ⟨P, p, k, y, seed, b₁, b₂, hp, hk, fit, room, ?_, ?_⟩
  · simp only [Signer.inputs, st0, st1, st2, st3, st5, show Signer.input O (⟨y, [v 0], [], 0 + 1⟩ : Signer P) (.take b₁) = _ from inp₁ _ _,
      show Signer.input O (⟨y, [v 1], [], 1 + 1⟩ : Signer P) (.take b₂) = _ from inp₂ _ _, Option.toList_some]
    simp only [at0.2, at1.2]
    simp only [Signer.input, hs, Option.toList_some, Option.toList_none]
    rfl
  · have run : (do let x ← sign.Signer.resume k 0#u64; @play O.ext p x [Call.nonce seed, .take b₁, .restart 0#u64, .nonce seed, .take b₂]) ⦃ _x out =>
        out.1.map plainOf = [a₁.id.plain, a₂.id.plain] ⦄ := by
      refine WP.spec_bind (((@signs _ O.ext O P p (plays_ext O) hp).1 k y hk).2 0#u64) fun x hx => ?_
      replace hx : IsSigner O x (⟨y, [], [], 0⟩ : Signer P) := hx
      refine WP.spec_mono (@play_spec O P _ O.ext p (plays_ext O) hp _ _ _ hx fit room) fun r h => h.2.1.trans ?_
      simp only [Signer.stored, Signer.added, st0, st1, st2, st3, st5]; rfl
    obtain ⟨⟨x, out⟩, e, h⟩ := WP.spec_imp_exists run
    refine ⟨x, out, e, ?_⟩
    rw [show out.1.map plainOf = _ from h, id₁, id₂]; rfl

/-- An oracle under which that run holds no clash. -/
def showing : Oracles := ⟨fun l p _ => if l = label "signer-nonce" then (p.getD 3 []).getD 0 0 else (p.getD 2 []).getD 17 0, fun _ _ _ => 0, fun _ _ _ => 0⟩
theorem showing_apart (kid : Bytes) : let v (c : ℕ) : Bytes := ofFn (showing.digest (label "signer-nonce") [zero32, le 4 0, zero32, le 8 c])
    ¬ Clashes showing [(label "signer-nonce", [zero32, le 4 0, zero32, le 8 0]), (label "label", [kid, ridZero, (under (v 0)).bytes, shownZero]),
      (label "signer-nonce", [zero32, le 4 0, zero32, le 8 1]), (label "label", [kid, ridZero, (under (v 1)).bytes, shownZero])] := by
  intro v
  have ne : label "label" ≠ label "signer-nonce" := by decide
  have n0 : showing.digest (label "signer-nonce") [zero32, le 4 0, zero32, le 8 0] = fun _ => 0 := by funext i; simp only [showing, if_true]; decide
  have n1 : showing.digest (label "signer-nonce") [zero32, le 4 0, zero32, le 8 1] = fun _ => 1 := by funext i; simp only [showing, if_true]; decide
  have at17 (u : Bytes) (c : Fin 256) : (under (c :: u)).bytes.getD 17 0 = c := by
    have w : (wire (under (c :: u)).groups ++ wire (under (c :: u)).signers).length = 17 := by simp [wire_length, under, asked]
    simp only [Request.bytes, List.append_assoc]
    rw [← List.append_assoc, List.getD_append_right _ _ _ _ (by omega), w]
    simp [under]
  have l0 : showing.digest (label "label") [kid, ridZero, (under (v 0)).bytes, shownZero] = fun _ => 0 := by
    funext i; simp only [showing, if_neg ne]
    show (under (v 0)).bytes.getD 17 0 = 0
    simp only [v, n0]; rw [List.ofFn_succ]; exact at17 _ _
  have l1 : showing.digest (label "label") [kid, ridZero, (under (v 1)).bytes, shownZero] = fun _ => 1 := by
    funext i; simp only [showing, if_neg ne]
    show (under (v 1)).bytes.getD 17 0 = 1
    simp only [v, n1]; rw [List.ofFn_succ]; exact at17 _ _
  have d : (fun _ : Fin 64 => (0 : Fin 256)) ≠ fun _ => 1 := fun e => absurd (congrFun e 0) (by decide)
  rintro ⟨x, hx, w, hw, e, ne', t⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hw
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
    first | exact ne' rfl | exact ne e | exact ne e.symm | (simp only [n0, n1, l0, l1] at t; first | exact d t | exact d t.symm)

/-- **New names are not new attempts.** Under some oracles a signer takes one lane of one group of one batch twice, across a
restart, with no clash of the digest, and stores it under two names. -/
theorem two_names [Wide] : ∃ (O : Oracles) (P : Setting) (p : key.Public) (k : key.HolderKey) (y : HolderKey P) (seed : Array U8 32#usize)
    (b₁ b₂ : Slice U8) (rid shown : Bytes) (r r' : Request) (u u' : List Bytes), let s : Signer P := ⟨y, [], [], 0⟩
    let calls := [Call.nonce seed, .take b₁, .restart 0#u64, .nonce seed, .take b₂]
    IsPublic p P ∧ IsHolderKey k y ∧ (∀ c ∈ calls, c.Fits) ∧ s.Room O calls ∧ ¬ Clashes O (s.inputs O calls) ∧
    s.inputs O calls = [(label "signer-nonce", u), (label "label", [P.kid, rid, r.bytes, shown]), (label "signer-nonce", u'),
      (label "label", [P.kid, rid, r'.bytes, shown])] ∧
    r.groups = r'.groups ∧ ∃ x out, (do let x ← sign.Signer.resume k 0#u64; @play O.ext p x calls) = ok (x, out) ∧ out.1.Nodup ∧
      out.1.map plainOf = [(ofFn (labelOf O P rid r shown), 0, 0), (ofFn (labelOf O P rid r' shown), 0, 0)] := by
  obtain ⟨P, p, k, y, seed, b₁, b₂, hp, hk, fit, room, inp, x, out, e, names⟩ := two_takes showing
  have apart := (congrArg (¬ Clashes showing ·) inp).mpr (showing_apart P.kid)
  have := (@once _).2 (X := showing.ext) showing P p k y 0#u64 _ (plays_ext _) hp hk fit room
  rw [e, WP.spec_ok] at this
  refine ⟨showing, P, p, k, y, seed, b₁, b₂, _, _, under _, under _, _, _, hp, hk, fit, room, apart, inp, ?_, x, out, e, (this.resolve_left apart).1, names⟩
  rfl
end Refine.GyreHelped.Witness
