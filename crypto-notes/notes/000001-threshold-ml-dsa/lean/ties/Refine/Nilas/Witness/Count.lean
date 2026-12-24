import Refine.Nilas.Statement.Public
import Refine.Nilas.Witness.SeedControlProof
/-!
# What the game on the code counts as a win, and that identity keys sign other strings

The controls of this folder win with one signature and no approval. Here the verifier passes two signatures, and the win is read at each
state: it needs a signer that was never corrupted and approved the message at most once. The second claim shows the move `other` at work.
-/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical
open Refine.Nilas.Seeded (Serves seen)

/-- A list of two keys with threshold two, a certificate for the key vector 0, and two signatures on the empty message. -/
def twoSigned (Y : Setting) (a : Rho × Mat) (z z' v₁ v₂ σ₁ σ₂ : Bytes) : Output :=
  ⟨slice (encodeList Y.set ⟨2, 2, 0, [z, z']⟩), slice (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a 0).encode ++
    (terms Witness.plainTerms).bytes ++ [v₁, v₂].flatten), 0#u64, slice [], slice [], [slice σ₁, slice σ₂]⟩
/-- Verify takes both vouches and both signatures, which differ. -/
def Taken {Y : Setting} (C : Outside Y) (g : Y.Table) (a : Rho × Mat) (z z' v₁ v₂ σ₁ σ₂ : Bytes) : Prop :=
  z ≠ z' ∧ σ₁ ≠ σ₂ ∧ (∀ e ∈ [(z, v₁), (z', v₂)], e.1.length = (if Y.set = 65 then 1952 else 2592) ∧ e.2.length = sigLen Y.set ∧
    (C.O g a).verify Y.set e.1 (Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes
      ⟨g (.list ⟨2, 2, 0, [z, z']⟩), [1, 2], PK.of a 0, ⟨0, 0, []⟩⟩)) e.2 = true) ∧
  ∀ σ ∈ [σ₁, σ₂], σ.length = 3309 ∧ (C.O g a).verify 0 (PK.of a 0).encode (Nilas.formatted [] []) σ = true
/-- **One approval does not cover two signatures, and two approvals or a corruption of each signer do.** The premises are met by calls whose Verify
takes all bytes. -/
def CountsApprovals : Prop :=
  (∀ (Y : Setting) (C : Outside Y) g a (x x' : Party) v₁ v₂ σ₁ σ₂, Y.T = 2 → Y.ids ≠ .MlDsa44 → Taken C g a x.key x'.key v₁ v₂ σ₁ σ₂ →
    ∃ st, ∀ s : State, s.parties = [x, x'] → s.broke = false →
      (@wins Y (C.X (C.O g a)) (twoSigned Y a x.key x'.key v₁ v₂ σ₁ σ₂) s ↔
        ∃ p ∈ [0, 1], p ∉ s.corrupt ∧ s.log.count (p, st, Nilas.formatted [] []) ≤ 1)) ∧
  ∀ Y : Setting, ∃ C : Outside Y, ∀ g a, ∃ z z' v₁ v₂ σ₁ σ₂, Taken C g a z z' v₁ v₂ σ₁ σ₂
/-- **Other strings are signed.** Under a context that is not one of vouches, the reply of an honest party is that of Sign on fresh coins, and Verify
takes each signature that it gives, in the game and under the public call. `Public.ContextLives` shows such a signature for FIPS 204. -/
def SignsOthers : Prop := ∀ (Y : Setting) (C : Outside Y) g a (s : State) p sd la id (ctx M : Slice U8), let O := C.O g a
  let m := Nilas.formatted (bytes ctx.val) (bytes M.val)
  s.parties[p]? = some ⟨sd, la, some id⟩ → p ∉ s.corrupt → id.set = Y.ids → Serves Y O id → ctx.val.length ≤ 255 →
  bytes ctx.val ≠ label "nilas/vouch" → bytes ctx.val ≠ label "nilas-87/vouch" →
  ∀ h ∈ [host (Y := Y) C.X O (.other p ctx M) s, Public.host C.X O (.other p ctx M) s],
    (Common.fixed g h).map (·.1) = (unif Coins).map (O.sign Y.set (bytes id.secret.val) m) ∧
    ∀ r ∈ (Common.fixed g h).support, ∀ σ ∈ r.1, O.verify Y.set (bytes id.public.val) m σ = true

open Aeneas.Std.WP
open Refine.Nilas.Seeded (two_keys set_of ofFn_fixed64)
set_option maxRecDepth 10000
theorem signsOthers : SignsOthers := fun Y C g a s p sd la id ctx M hp hc hi hv l c₁ c₂ => by
  have free : ¬ Nilas.Reserved Y.T (bytes ctx.val) (bytes M.val) := fun h => c₁ h.1
  have e : Public.host C.X (C.O g a) (.other p ctx M) s = host (Y := Y) C.X (C.O g a) (.other p ctx M) s := by
    simp only [host, Public.host, identity_sign_eq, if_neg (not_or.2 ⟨c₁, c₂⟩), free, not_false_eq_true, and_true]
    rfl
  rw [e]
  intro h hh
  obtain rfl : h = host (Y := Y) C.X (C.O g a) (.other p ctx M) s := by simpa using hh
  have law : (Common.fixed g (host (Y := Y) C.X (C.O g a) (.other p ctx M) s)).map (·.1) =
      (unif Coins).map ((C.O g a).sign Y.set (bytes id.secret.val) (Nilas.formatted (bytes ctx.val) (bytes M.val))) := by
    simp only [host, hp, if_pos (And.intro hc free)]
    refine (PMF.map_bind _ _ _).trans (congrArg (PMF.bind (unif Coins)) (funext fun rnd => (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)))
    obtain ⟨r, er, post⟩ := spec_imp_exists (identity_sign_any_spec (C.runs g a).1 id ctx M (arr 32#usize rnd))
    rw [if_pos l, hi, show Rust.fixed 32 (arr 32#usize rnd).val = rnd from fixed_arr 32#usize _] at post
    rw [value_ok er]
    generalize (C.O g a).sign Y.set (bytes id.secret.val) _ rnd = σ at post ⊢
    rcases σ with _ | σ <;> rcases r with w | _
    exacts [post.elim, rfl, congrArg some post, post.elim]
  refine ⟨law, fun r hr σ hσ => ?_⟩
  obtain ⟨rnd, -, e⟩ := (PMF.mem_support_map_iff ..).1 (law ▸ (PMF.mem_support_map_iff Prod.fst _ _).2 ⟨r, hr, rfl⟩)
  have ok := hv.2 (Nilas.formatted (bytes ctx.val) (bytes M.val)) rnd σ
  rw [hi] at ok
  exact (ok (e.trans hσ)).2

theorem counted_verdict {Y : Setting} {C : Outside Y} {g a z z' v₁ v₂ σ₁ σ₂} (hs : Y.set = 65 ∨ Y.set = 87)
    (h : Taken C g a z z' v₁ v₂ σ₁ σ₂) : Short (twoSigned Y a z z' v₁ v₂ σ₁ σ₂).cert ∧
    ∃ st, @verdict (C.X (C.O g a)) (twoSigned Y a z z' v₁ v₂ σ₁ σ₂) = some (some ([1, 2], st)) := by
  let _ : nilas.Ext := C.X (C.O g a)
  have hX := (C.runs g a).1
  have big := Witness.max_ge
  obtain ⟨ne, -, hv, hσ⟩ := h
  have hz := (hv _ (.head _)).1; have hz' := (hv _ (.tail _ (.head _))).1
  obtain ⟨⟨wf, nd⟩, eL⟩ := two_keys hs hz hz' ne
  rw [eL] at nd
  have sl : sigLen Y.set ≤ 4627 := by unfold sigLen; split <;> omega
  have l₁ : v₁.length = _ := (hv _ (.head _)).2.1
  have l₂ : v₂.length = _ := (hv _ (.tail _ (.head _))).2.1
  have len : (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a 0).encode ++ (terms Witness.plainTerms).bytes ++
      [v₁, v₂].flatten).length ≤ 2 ^ 30 := by
    simp only [List.length_append, Signs.le_len, Signs.byteList_length, encode_len, Witness.plain_bytes, List.length_replicate,
      List.flatten_cons, List.flatten_nil, List.length_cons, List.length_nil, l₁, l₂]; omega
  obtain ⟨rv, ev, hl⟩ := spec_imp_exists (holds_of_decode hX (slice (encodeList Y.set ⟨2, 2, 0, [z, z']⟩)))
  rcases rv with v | _
  swap; · exact absurd wf hl
  have hl := hl.2
  rw [eL] at hl
  have enc : Encodable Y.set (b := Y.row.b) (.list ⟨2, 2, 0, [z, z']⟩) :=
    ⟨⟨le_rfl, le_rfl, (by decide : 2 ≤ 128), Nat.two_pow_pos 64, rfl⟩, fun k hk => by
      rcases List.mem_pair.1 hk with rfl | rfl
      exacts [hz, hz']⟩
  have eh : bytes v.hash.val = List.ofFn (g (.list ⟨2, 2, 0, [z, z']⟩)) := by
    rw [← C.tables g a _ enc, ← ofFn_fixed64, hl.2.2.2.2.2.2.2.2]
    exact ((ofFn_fix_le 64 _ (by simp [first])).trans (List.take_of_length_le (by simp [first]))).symm
  obtain ⟨k, ek, k2, k3, k4⟩ := Signs.check_takes hX hl nd (S := [1, 2]) (vs := [v₁, v₂]) (Code.bytes_slice len) rfl ⟨by simp, by simp⟩
    (by rw [Witness.terms_plain]; exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩) (encode_len _) rfl
    (fun σ h => by rcases List.mem_pair.1 h with rfl | rfl <;> assumption)
    fun j p σ c1 c2 => by
      rw [eh, Witness.terms_plain]
      rcases j with _ | _ | j <;> simp at c1 c2 <;> subst c1 c2
      exacts [⟨z, rfl, (hv _ (.head _)).2.2⟩, ⟨z', rfl, (hv _ (.tail _ (.head _))).2.2⟩]
  rw [Witness.terms_plain] at k4
  rw [show [1, 2].length = 2 from rfl] at ek
  have pass (σ) (m : σ ∈ [σ₁, σ₂]) : certificate.Certified.verify k 0#u64 (slice []) (slice []) (slice σ) = ok true := by
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (verifiesSignature _ _ k 0#u64 (slice []) (slice []) (slice σ) hX)
    obtain rfl : b = true := hb.2 ⟨⟨(congrArg (·.notBefore) k4).le, Nat.zero_le _⟩, by rw [← bytes_length, slice_nil]; simp, by
      rw [k3, slice_nil, Code.bytes_slice ((hσ σ m).1.le.trans (by decide))]; exact (hσ σ m).2⟩
    exact eb
  obtain ⟨st, est, -⟩ := spec_imp_exists (statement_spec v k.signers.deref k.pk.deref k.terms (by
    have a1 := congrArg List.length k2
    have a2 := congrArg List.length k3
    have a3 := congrArg (·.free.length) k4
    simp only [nats_length, bytes_length, encode_len, terms, List.length_cons, List.length_nil] at a1 a2 a3
    simp only [deref_val]; omega))
  refine ⟨short_slice len, bytes st.val, ?_⟩
  simp only [verdict, twoSigned, value_ok ev, value_ok ek, Option.bind_some, List.mapM_cons, List.mapM_nil, value_ok (pass σ₁ (.head _)),
    value_ok (pass σ₂ (.tail _ (.head _))), value_ok est, Option.map_some, Option.pure_def, Option.bind_eq_bind, List.all_cons, List.all_nil, id,
    Bool.and_true, if_true, k2]

theorem countsApprovals : CountsApprovals := by
  refine ⟨fun Y C g a x x' v₁ v₂ σ₁ σ₂ hT hi h => ?_, fun Y => ?_⟩
  · obtain ⟨sh, st, e⟩ := counted_verdict (set_of hi) h
    obtain ⟨ne, nσ, hv, hσ⟩ := h
    obtain ⟨-, eL⟩ := two_keys (set_of hi) (hv _ (.head _)).1 (hv _ (.tail _ (.head _))).1 ne
    have l₁ : v₁.length = _ := (hv _ (.head _)).2.1
    have l₂ : v₂.length = _ := (hv _ (.tail _ (.head _))).2.1
    have sl : sigLen Y.set ≤ 4627 := by unfold sigLen; split <;> omega
    refine ⟨st, fun s hs hb => ?_⟩
    unfold wins
    rw [e, hb]
    have len : (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a 0).encode ++ (terms Witness.plainTerms).bytes ++
        [v₁, v₂].flatten).length ≤ 2 ^ 30 := by
      simp only [List.length_append, Signs.le_len, Signs.byteList_length, encode_len, Witness.plain_bytes, List.length_replicate,
        List.flatten_cons, List.flatten_nil, List.length_cons, List.length_nil, l₁, l₂]; omega
    have dates : termsOf ((bytes (twoSigned Y a x.key x'.key v₁ v₂ σ₁ σ₂).cert.val).drop (1 + 2 + 1952)) =
        some (terms Witness.plainTerms, 17) := by
      rw [twoSigned, bytes_slice len, List.append_assoc _ (terms _).bytes, List.drop_left' (by
        simp only [List.length_append, Signs.le_len, Signs.byteList_length, encode_len, List.length_cons, List.length_nil]),
        Witness.termsOf_plain]
    have apart : (slice σ₁).val ≠ (slice σ₂).val := fun c => nσ (by
      rw [← bytes_slice (x := σ₁) ((hσ _ (.head _)).1.le.trans (by decide)), c,
        bytes_slice ((hσ _ (.tail _ (.head _))).1.le.trans (by decide))])
    rw [hT, dates]
    simp only [twoSigned, eL, slice_nil, hs, Witness.terms_plain]
    refine ⟨fun w => ?_, fun ⟨p, hp, hc, hn⟩ => .inr ⟨sh, trivial, trivial, by simpa using apart, .inr (.inr ?_)⟩⟩
    · obtain ⟨-, -, -, -, w | w | ⟨j, hj, p, y, h1, h2, -, h4⟩⟩ := w.resolve_left (by simp)
      · exact absurd ⟨rfl, by simp [Rising]⟩ w
      · exact absurd ⟨_, rfl, le_rfl, Nat.zero_le _⟩ w.2
      · refine ⟨p, ?_, h2, Nat.le_of_lt_succ h4⟩
        have := (List.getElem?_eq_some_iff.1 h1).1
        simp only [List.length_cons, List.length_nil] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · rcases List.mem_pair.1 hp with rfl | rfl
      exacts [⟨1, by simp, 0, x, rfl, hc, rfl, Nat.lt_succ_of_le hn⟩, ⟨2, by simp, 1, x', rfl, hc, rfl, Nat.lt_succ_of_le hn⟩]
  · refine ⟨outsideWith Y (fun g a => ⟨fun x => g (.h x), fun _ => a.2, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ => true⟩)
      (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩, fun g a =>
      ⟨.replicate (if Y.set = 65 then 1952 else 2592) 0, .replicate (if Y.set = 65 then 1952 else 2592) 1,
        .replicate (sigLen Y.set) 0, .replicate (sigLen Y.set) 0, .replicate 3309 0, .replicate 3309 1, fun c => ?_, fun c => ?_,
        fun e he => ?_, fun σ hσ => ?_⟩⟩
    · exact absurd ((List.replicate_right_inj (by split <;> omega)).1 c) (by decide)
    · exact absurd ((List.replicate_right_inj (by omega)).1 c) (by decide)
    · rcases List.mem_pair.1 he with rfl | rfl <;> exact ⟨List.length_replicate, List.length_replicate, rfl⟩
    · rcases List.mem_pair.1 hσ with rfl | rfl <;> exact ⟨List.length_replicate, rfl⟩
end Refine.Nilas.Code
