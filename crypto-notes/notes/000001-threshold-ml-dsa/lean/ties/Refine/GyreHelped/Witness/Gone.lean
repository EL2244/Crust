import Refine.GyreHelped.Proof.Gone
import Refine.GyreHelped.Witness.Restart
/-! # Dropped names and nonces: the claim has content, and it binds names alone -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- A name is held before `close`, with no clash, and its lane is held again under the label of a second request for the same group. -/
theorem lane_back [Wide] : ∃ (O : Oracles) (P : Setting) (p : key.Public) (k : key.HolderKey) (y : HolderKey P) (before after : List Call)
    (l : Array U8 _) (rid shown : Bytes) (r r' : Request),
    let s : Signer P := ⟨y, [], [], 0⟩
    let c := Call.close l 0#u32 0#u32
    let calls := before ++ c :: after
    IsPublic p P ∧ IsHolderKey k y ∧ (∀ d ∈ calls, d.Fits) ∧ s.Room O calls ∧ ¬ Clashes O (s.inputs O calls) ∧ r.groups = r'.groups ∧
    ∃ x x', (do let x ← sign.Signer.resume k 0#u64; let u ← @play O.ext p x before; let v ← @play O.ext p u.1 (c :: after); ok (u.1, v.1)) = ok (x, x') ∧
      (l, 0#u32, 0#u32) ∈ x.attempts.val.map nameOf ∧ bytes l.val = ofFn (labelOf O P rid r shown) ∧
      (x'.attempts.val.map nameOf).map plainOf = [(ofFn (labelOf O P rid r' shown), 0, 0)] := by
  let O := showing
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
  obtain ⟨l, hl⟩ := exists_array 64#usize (b := ofFn a₁.id.1) (by simp only [List.length_ofFn]; rfl)
  have nm : ((fixed 64 l.val, .ofNat _ (0#u32).val, .ofNat _ (0#u32).val) : Name) = a₁.id := by
    refine Prod.ext (List.ofFn_injective ((ofFn_fixed 64 _ (by simp)).trans hl)) ?_
    rw [id₁]; rfl
  have at0 := nonce_below (O := O) (s := (⟨y, [], [], 0⟩ : Signer P)) (by norm_num) seed
  have at1 := nonce_below (O := O) (s := (⟨y, [], [], 1⟩ : Signer P)) (by norm_num) seed
  have st0 : Signer.step O (⟨y, [], [], 0⟩ : Signer P) (.nonce seed) = ⟨y, [v 0], [], 0 + 1⟩ := by rw [at0.1, hs]; rfl
  have st1 : Signer.step O (⟨y, [], [], 1⟩ : Signer P) (.nonce seed) = ⟨y, [v 1], [], 1 + 1⟩ := by rw [at1.1, hs]; rfl
  have st2 : Signer.step O (⟨y, [v 0], [], 0 + 1⟩ : Signer P) (.take b₁) = ⟨y, [], [(a₁, .held)], 1⟩ := by
    simp only [Signer.step, Signer.take]
    rw [show accept O y [v 0] (bytes b₁.val) = _ from one₁, List.erase_cons_head]; rfl
  have st3 : Signer.step O (⟨y, [], [(a₁, .held)], 1⟩ : Signer P) (.close l 0#u32 0#u32) = ⟨y, [], [], 1⟩ := by
    simp only [Signer.step, nm, Signer.place]
    rw [List.findIdx_cons, decide_eq_true rfl, if_pos rfl]; rfl
  have st5 : Signer.step O (⟨y, [v 1], [], 1 + 1⟩ : Signer P) (.take b₂) = ⟨y, [], [(a₂, .held)], 2⟩ := by
    simp only [Signer.step, Signer.take]
    rw [show accept O y [v 1] (bytes b₂.val) = _ from one₂, List.erase_cons_head]; rfl
  have fit1 : ∀ c ∈ [Call.nonce seed, .take b₁], c.Fits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, sb₁⟩
  have fit2 : ∀ c ∈ [Call.close l 0#u32 0#u32, .nonce seed, .take b₂], c.Fits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, trivial, sb₂⟩
  have room : Signer.Room O (⟨y, [], [], 0⟩ : Signer P) ([.nonce seed, .take b₁] ++ [.close l 0#u32 0#u32, .nonce seed, .take b₂]) := by
    simp only [List.cons_append, List.nil_append, Signer.Room, st0, st1, st2, st3]; simp [Small]
  obtain ⟨r1, r2⟩ := Signer.Room.split _ room
  refine ⟨O, P, p, k, y, [.nonce seed, .take b₁], [.nonce seed, .take b₂], l, ridZero, shownZero, under (v 0), under (v 1), hp, hk,
    fun d hd => (List.mem_append.1 hd).elim (fit1 d) (fit2 d), room, ?_, rfl, ?_⟩
  · have inp : Signer.inputs O (⟨y, [], [], 0⟩ : Signer P) ([.nonce seed, .take b₁] ++ [.close l 0#u32 0#u32, .nonce seed, .take b₂]) =
        [(label "signer-nonce", [zero32, le 4 0, zero32, le 8 0]), (label "label", [P.kid, ridZero, (under (v 0)).bytes, shownZero]),
        (label "signer-nonce", [zero32, le 4 0, zero32, le 8 1]), (label "label", [P.kid, ridZero, (under (v 1)).bytes, shownZero])] := by
      simp only [List.cons_append, List.nil_append, Signer.inputs, st0, st1, st2, st3, st5,
        show Signer.input O (⟨y, [v 0], [], 0 + 1⟩ : Signer P) (.take b₁) = _ from inp₁ _ _,
        show Signer.input O (⟨y, [v 1], [], 1 + 1⟩ : Signer P) (.take b₂) = _ from inp₂ _ _, Option.toList_some]
      simp only [at0.2, at1.2]
      simp only [Signer.input, hs, Option.toList_some, Option.toList_none]
      rfl
    exact (congrArg (¬ Clashes showing ·) inp).mpr (showing_apart P.kid)
  · have run : (do let x ← sign.Signer.resume k 0#u64; let u ← @play O.ext p x [.nonce seed, .take b₁]
                   let v ← @play O.ext p u.1 [.close l 0#u32 0#u32, .nonce seed, .take b₂]; ok (u.1, v.1)) ⦃ x x' =>
        (l, 0#u32, 0#u32) ∈ x.attempts.val.map nameOf ∧ (x'.attempts.val.map nameOf).map plainOf = [a₂.id.plain] ⦄ := by
      refine WP.spec_bind (((@signs _ O.ext O P p (plays_ext O) hp).1 k y hk).2 0#u64) fun x hx => ?_
      replace hx : IsSigner O x (⟨y, [], [], 0⟩ : Signer P) := hx
      refine WP.spec_bind (@play_spec O P _ O.ext p (plays_ext O) hp _ _ _ hx fit1 r1) fun u hu => ?_
      refine WP.spec_bind (@play_spec O P _ O.ext p (plays_ext O) hp _ _ _ hu.1 fit2 r2) fun w hw => ?_
      have h1 := hu.1
      have h2 := hw.1
      simp only [List.foldl_cons, List.foldl_nil, st0, st1, st2, st3, st5] at h1 h2
      refine (WP.spec_ok _).2 ⟨?_, h2.names⟩
      have e : plainOf (l, 0#u32, 0#u32) = a₁.id.plain := by
        refine Prod.ext hl ?_
        rw [id₁]; rfl
      exact (h1.mem_names e).2 (by simp)
    obtain ⟨⟨x, x'⟩, e, h1, h2⟩ := WP.spec_imp_exists run
    refine ⟨x, x', e, h1, by rw [hl, id₁], ?_⟩
    rw [show _ = _ from h2, id₂]; rfl

/-- Under any oracles a nonce is live before `forget_nonce`, with no clash. -/
theorem forget_met [Wide] (O : Oracles) : ∃ (P : Setting) (p : key.Public) (k : key.HolderKey) (y : HolderKey P) (seed : Array U8 32#usize)
    (v : Array U8 _),
    let s : Signer P := ⟨y, [], [], 0⟩
    let calls := [Call.nonce seed] ++ Call.forget v :: []
    IsPublic p P ∧ IsHolderKey k y ∧ (∀ d ∈ calls, d.Fits) ∧ s.Room O calls ∧ ¬ Clashes O (s.inputs O calls) ∧
    ∃ u, (do let x ← sign.Signer.resume k 0#u64; @play O.ext p x [.nonce seed]) = ok u ∧ v ∈ u.1.nonces.val := by
  obtain ⟨rho, A, hA⟩ := expands
  let P := least (rho, Fips204.toMat A)
  obtain ⟨p, hp⟩ := exists_public P rfl ⟨A, hA, rfl⟩
  let y : HolderKey P := keyZero _
  obtain ⟨k, hk⟩ := exists_holderKey y (fun _ => rfl) fun _ => rfl
  obtain ⟨seed, hs⟩ := exists_array 32#usize (b := zero32) rfl
  let s : Signer P := ⟨y, [], [], 0⟩
  obtain ⟨v, hv⟩ := exists_array 64#usize (b := (s.nonce O zero32).1) (by simp [Signer.nonce])
  have at0 := nonce_below (O := O) (s := (⟨y, [], [], 0⟩ : Signer P)) (by norm_num) seed
  have st1 : Signer.step O (⟨y, [], [], 0⟩ : Signer P) (.nonce seed) = ⟨y, [(s.nonce O zero32).1], [], 1⟩ := by rw [at0.1, hs]; rfl
  refine ⟨P, p, k, y, seed, v, hp, hk, by simp [Call.Fits], ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, Signer.Room, st1]; simp [Small]
  · rintro ⟨x, hx, w, hw, -, d, -⟩
    simp only [List.cons_append, List.nil_append, Signer.inputs, at0.2] at hx hw
    simp only [Signer.input, Option.toList_some, Option.toList_none, List.append_nil, List.mem_singleton] at hx hw
    exact d (by rw [hx, hw])
  · have run : (do let x ← sign.Signer.resume k 0#u64; @play O.ext p x [.nonce seed]) ⦃ u => v ∈ u.1.nonces.val ⦄ := by
      refine WP.spec_bind (((@signs _ O.ext O P p (plays_ext O) hp).1 k y hk).2 0#u64) fun x hx => ?_
      replace hx : IsSigner O x (⟨y, [], [], 0⟩ : Signer P) := hx
      refine WP.spec_mono (@play_spec O P _ O.ext p (plays_ext O) hp _ _ _ hx (by simp [Call.Fits]) (by simp [Signer.Room, Small])) fun u hu => ?_
      have h1 := hu.1
      simp only [List.foldl_cons, List.foldl_nil, st1] at h1
      exact (h1.mem_nonces v).2 (by simp [hv])
    exact WP.spec_imp_exists run

/-- No call answers on a name that is not held. -/
theorem silent {O : Oracles} {P : Setting} (s : Signer P) (n : Name) (out : n ∉ s.held.map (·.1.id)) (c : Call) :
    ∀ a ∈ s.says O c, a.2 ≠ n.bytes := by
  intro a ha e
  rcases round_cases (O := O) s c with ⟨z, -⟩ | ⟨m, at', t, h, z, -⟩
  · rw [z] at ha; exact absurd ha List.not_mem_nil
  rw [z, List.mem_singleton] at ha
  subst ha
  have mn : m = n := (Name.bytes_append_inj (a := []) (b := []) (by simpa using e)).1
  subst mn
  obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 h
  have t : s.held[s.place m].1.id = m := of_decide_eq_true (List.findIdx_getElem (xs := s.held) (w := lt))
  exact out (t ▸ List.mem_map_of_mem (f := fun x : Attempt P × Stage => x.1.id) (List.getElem_mem lt))
/-- No take passes on a nonce that is not live. -/
theorem no_take {O : Oracles} {P : Setting} (key : HolderKey P) (live : List Bytes) (b : Bytes) (x) (rd : read (takeBytes P.k) b = some x)
    (out : x.1.1.nonceOf P key.me ∉ live) : ∃ e, (accept O key live b).1 = .error e := by
  rcases accept_cases O key live b with ⟨h, -⟩ | ⟨x', l, rd', mem, -⟩
  · exact h
  · rw [rd] at rd'; cases rd'; exact absurd mem out
end Refine.GyreHelped.Witness
