import Sylvanite.Spec.Traced.Final.Mode
/-! What the games with traces show: each call of the scheme shows the trace in its field of `Traces` (`traced_shows`), and for
the servers' calls that is the traces of the functions of api.rs in the order of the calls, in every variant (`server_traces`).
The traces of the hash layer may show lengths (`lengths_show`). -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Witness.Traced
open Final Bridge Leak Impl Impl.Code Leak.Of.sylvanite_core

theorem traced_shows (c : Calls) (t : Traces c) {L} (S : Scheme Final.Bytes (RB Final.Bytes Block) L) :
    let T := c.traced t S; let C := c.scheme S
    (∀ s, T.keyGen s = seen ((slice s).map t.generate) <$> C.keyGen s) ∧
    (∀ k, T.upkeep k = seen (t.upkeep k) <$> C.upkeep k) ∧
    (∀ k a b, T.blindEval k a b = seen (on₂ (t.blindEval k) a b) <$> C.blindEval k a b) ∧
    (∀ k a b, T.evaluate k a b = seen (on₂ (t.evaluate k) a b) <$> C.evaluate k a b) ∧
    (∀ k a b y, T.verify k a b y = seen ((slice a).bind fun a => on₂ (t.verify k a) b y) <$> C.verify k a b y) ∧
    (∀ pk, T.validate pk none = seen ((slice pk).map (t.validate · none)) <$> C.validate pk none) ∧
    (∀ pk r, T.validate pk (some r) = seen (on₂ (fun pk r => t.validate pk (some r)) pk r) <$> C.validate pk (some r)) ∧
    (∀ a b, T.stored a b = seen (on₂ t.stored a b) <$> C.stored a b) ∧
    (∀ k a xs, T.blind k a xs =
      (fun rnd => seen ((vecs xs).bind fun v => on₂ (t.blind k · v) a rnd) (c.blindOn k a xs rnd)) <$> Comp.coin S.seed) ∧
    (∀ st r, T.finalize st r = Prod.map (seen ((slice r).map (t.finalize st))) id <$> C.finalize st r) ∧
    ∀ b tr (x : Unit), seen (some tr) (some b, x) = (some (b, tr), x) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The scheme of the games is the interface with these traces. -/
theorem mode_shows [δ : Dict] (id m) {L} (S : Scheme Final.Bytes (RB Final.Bytes Block) L) (O) (h : Hashing O) (d) :
    modeOn h d id m S = (@apiMode O h id m).traced (modeTraces h d id m) S ∧
    tracedIn id m S O = modeOn (.oracle O) δ.d id m S := ⟨rfl, rfl⟩

open api in
/-- Where the earlier calls succeed, the trace lists every function that is called. -/
theorem server_traces {O} (h : Hashing O) (d id) (m : Mode) (k : Server) : letI := h.toHasher
    let T := modeTraces h d id m
    -- key generation: make the key `k`, load it again and, without double decryption, switch that off
    (∀ (s : Code.Str) (e : s.val.length = num(digestBytes)) pk sk srv, let s' : Array U8 num(digestBytes)#usize := .make _ s.val e
      (if m.twice then Server.from_seed id s' else Server.generate id s') = .ok (.Ok (k, pk)) →
      k.to_bytes = .ok sk → Server.load id sk.deref = .ok (.Ok srv) →
      T.generate s = (if m.twice then Server.from_seed.tr d id s' else Server.generate.tr d id s') ++
        Server.to_bytes.tr k ++ Server.load.tr d id sk.deref ++ if m.check then [] else Server.skip_fault_check.tr srv) ∧
    -- upkeep: load the key and its evaluation key again, compute and check the public key, make the key from its seed
    (∀ sk srv ek ev pk r (e : (seedIn k).val.length = num(digestBytes)),
      k.to_bytes = .ok sk → Server.load id sk.deref = .ok (.Ok srv) → srv.evaluation_key = .ok ek →
      Evaluator.load id ek.deref = .ok (.Ok ev) → srv.public_key = .ok (.Ok pk) →
      k.check_public_key pk.deref = .ok (.Ok ()) → k.key_ref = .ok r →
      T.upkeep k = Server.to_bytes.tr k ++ Server.load.tr d id sk.deref ++ Server.evaluation_key.tr srv ++
        Evaluator.load.tr id ek.deref ++ Server.public_key.tr d srv ++ Server.check_public_key.tr d k pk.deref ++
        Server.key_ref.tr k ++ Server.from_seed_expecting.tr d id (.make _ _ e) r) ∧
    (∀ t r, T.blindEval k t r = Server.blind_evaluate.tr d k r t) ∧
    -- Evaluate, at the server or under the exported key, and Verify
    ∀ t x y ek ev, k.evaluation_key = .ok ek → Evaluator.load id ek.deref = .ok (.Ok ev) →
      let load := Server.evaluation_key.tr k ++ Evaluator.load.tr id ek.deref
      T.evaluate k t x = (if m.exported then load ++ Evaluator.evaluate.tr d ev x t else Server.evaluate.tr d k x t) ∧
      T.verify k t x y = load ++ Evaluator.verify.tr d ev x t y := by
  refine ⟨fun s e pk sk srv a b c => ?_, fun sk srv ek ev pk r e a b c f g i j => ?_, fun _ _ => rfl,
    fun t x y ek ev a b => ⟨?_, ?_⟩⟩
  · cases ht : m.twice <;> simp only [ht, if_true, Bool.false_eq_true, if_false] at a <;>
      simp [modeTraces, tracesOn, thenTr, Tr.seq, Tr.after, withDigest, andThen, mapOk, ht, e, a, b, c]
  all_goals simp [modeTraces, tracesOn, thenTr, Tr.seq, Tr.after, rekeyed, evaluator, andThen, *]

/-- Hash calls that show the length of the state and of each slice. -/
def lengths : HashTr Strings := ([], fun h x => [.see [h.length, x.length]], fun h _ => [.see [h.length]],
  fun h => [.see [h.length]], fun h => [.see [h.length]], fun h x => [.see [h.length, x.length]],
  fun _ a b => [.see [a.length, b.length]], fun _ a => [.see [a.length]], fun _ _ _ _ => [], ())

/-- `Dict` allows these traces. -/
theorem lengths_show : ∃ δ : Dict, δ.d = lengths :=
  have n : Good true 8 [] := ⟨fun _ _ _ _ h => h, fun _ => rfl⟩
  have g l : Good true 8 [.see l] := ⟨fun _ _ _ _ h => h, fun _ => rfl⟩
  ⟨{ d := lengths
     quiet := ⟨n, fun _ _ => g _, fun _ _ => g _, fun _ => g _, fun _ => g _, fun _ _ => g _, fun _ _ _ => g _, fun _ _ => g _,
       fun _ _ _ _ => n, trivial⟩
     unhashed := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
       fun _ _ _ _ => rfl, trivial⟩
     absorb _ _ _ _ e e' := by simp only [lengths, e, e']
     absorb_word _ _ _ _ e := by simp only [lengths, e]
     finish _ _ e := by simp only [lengths, e]
     block _ _ e := by simp only [lengths, e]
     squeeze _ _ _ _ e e' := by simp only [lengths, e, e']
     hash_block _ _ _ _ _ _ e e' := by simp only [lengths, e, e']
     hash4 _ _ _ _ e := by simp only [lengths, e]
     block4 _ _ _ _ _ _ _ _ := rfl }, rfl⟩

end Sylvanite.Witness.Traced
