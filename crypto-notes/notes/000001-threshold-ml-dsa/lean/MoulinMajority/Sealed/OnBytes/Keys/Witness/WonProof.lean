import MoulinMajority.Sealed.OnBytes.Keys.Witness.StoresRun
import MoulinMajority.Sealed.OnBytes.Keys.Witness.WonStatement
import MoulinMajority.Sealed.OnBytes.Witness.Wins
/-! # A run on bytes that wins the goal under the key's own approvals: proofs -/
noncomputable section
namespace MoulinMajority.ByteMove.Run
open MoulinMajority.Witness
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Witness MoulinMajority.ByteMove.Run.Script
theorem keyRun_quiet : ∃ g T B key v, KeyRun g T B 0 (fun _ => 0) key v ∧ ∀ x, g (.h x) = 0 := by
  obtain ⟨T, δ, N, κ, key, he, hl, -⟩ := MoulinMajority.Sealed.Keys.Seen.key_zero (fun | .h _ => 0 | .a _ => 0 | .tie .. => 0) fun _ _ _ _ => rfl
  obtain ⟨B, v, h⟩ := keyRun_of he hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := he.long; omega⟩
  have e : ((D (.keygen 0) T δ keyR (n + 1)).reply 1).sid = 0 := by
    have := L_head (.keygen 0) T δ keyR n
    simp only [D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl
  exact ⟨_, _, B, key, v, e ▸ h, fun _ => rfl⟩
end MoulinMajority.ByteMove.Run
namespace MoulinMajority.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.ByteMove.Run (lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
theorem quietPlot : ∃ S : Plot, S.Ok ∧ ∀ x, S.g (.h x) = 0 := by
  obtain ⟨g, T, B, key, v, ⟨κ, A, q, ⟨pl, -, p, e, p0, pd, pe⟩, -, -, ⟨l0, e', ll⟩, st⟩, hz⟩ := MoulinMajority.ByteMove.Run.keyRun_quiet
  refine ⟨⟨g, T, B, key, κ, A, q, p⟩, ⟨pl, p0, pd, fun n hn j => ?_, l0, fun n hn j => ?_, fun n hn j m k a => ?_, fun j => (st j).2.1.imp fun _ h => h.1⟩, hz⟩
  · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j
    exact ⟨m, k, a, b, c, d.2.1, f⟩
  · rcases hn.lt_or_eq with hn | rfl
    · obtain ⟨m, k, a, b, -⟩ := ll n hn j; exact ⟨m, k, a, b⟩
    · exact (st j).2.2
  · obtain ⟨m', k', a', -, c, d⟩ := ll n hn j
    cases a.symm.trans a'
    exact ⟨c.2.1, d⟩
/-- The goal is met on one path of the game on bytes, and not through a ciphertext with two secrets. -/
def WonOnBytes : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (a : Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  ∃ y ∈ (fixed (tableAt g f 0) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => sending T K l)).support,
    ¬ RealKem.Twice K T.wire (asRead y.2) ∧ eval (tableAt g f 0) ((forgedHere a (RealKem.plain (asRead y.2))).via (T.oracle (fun _ => []) []))
theorem won : WonOnBytes := by
  obtain ⟨S, ok, hz⟩ := quietPlot
  obtain ⟨f, tb⟩ := tablePart S.g S.T ok.plain
  have all := all_rounds (N := 28) (X := fun n D => ∃ l, ∀ m, Stands S n D (after (tableAt S.g f m) l start))
    (fun n hn D j hj ⟨l, h⟩ => ⟨l ++ [(j, bid S n j)], fun m => by
      obtain ⟨a, q, -, st⟩ := tb m
      have h := h m
      rw [after_snoc]
      generalize after (tableAt S.g f m) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := st c j (bid S n j) h.clear (by unfold bid; split_ifs; exacts [.inl rfl, .inr ⟨_, rfl⟩])
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃⟩ := steps ok formPart (q j) hn dk
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃⟩)
    (fun n _ ⟨l, h⟩ => ⟨l, fun m => ⟨(h m).clear, fun j => lvl_next n j ▸ (h m).desk j, (h m).marks, fun j => lvl_next n j ▸ (h m).line j,
      fun ⟨j, v⟩ => (h m).stored ⟨j, lvl_next n j ▸ v⟩⟩⟩)
    ⟨[], fun _ => stands_start S⟩ 28 le_rfl
  obtain ⟨l, h⟩ := all
  obtain ⟨a, -, mem, -⟩ := tb 0
  obtain ⟨bu, ca, st, tw, -⟩ := (h 0).ends
  refine ⟨Tri, site, kem, S.g, f, l, ⟨S.key, [], ⟨take 48 (0 : Common.Out), 0, fun _ => false⟩⟩, MoulinMajority.Witness.trio_ok 1,
    fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), MoulinMajority.ByteMove.Wit.plain_fail, _, mem _, tw, ?_⟩
  have no : ¬ ExcusedHere (seen (after (tableAt S.g f 0) l start)) S.key [] := by
    rintro ⟨k, s, ts, sk, -, -, sub, big, app⟩
    have three : 3 ≤ Tri.threshold k.committee := le_rfl
    obtain ⟨j, hj⟩ : s.Nonempty := card_pos.1 (by omega)
    obtain ⟨i, -, run, o, n, m⟩ := app j (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
    cases ((h 0).marks _ _ _ _ _ m).1
  rw [eval_via, forgedHere, eval_bind, eval_pure]
  refine ⟨?_, st, no, bu, ca⟩
  show eval _ (Prog.via _ _)
  rw [eval_via]
  have e : (fun z : Ora => eval (fun z => eval (tableAt S.g f 0) (site.oracle (G := Tri) (fun _ => []) [] z)) (Prog.ask (Sum.inl (Sum.inl z)) Prog.ret : Prog (Oracle Tri) (Oracle.Ans Tri) _)) = S.g := funext fun _ => rfl
  erw [e]
  simp only [KeyOnly.accepts, verify, recompute, digest, eval_bind, eval_pure, eval_call]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : centred (0 : Vec 5 Fq) = fun _ => 0 := funext fun _ => by simp [centred]
    rw [this]; simp [size]
  · exact congrArg (take 48) (hz _).symm
  · simp [KeyOnly.weight]
theorem support' {G : Setup} (o : (z : Octet G) → Octet.Ans G z) (z) : o z ∈ (Octet.law G z).support := by
  rcases z with z | x
  · exact OnBytes.octet_support (fun z => o (.inl z)) z
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
/-- The chance of the goal on bytes is above 0, with no credit for a ciphertext with two secrets. -/
theorem won_chance : ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (A : Threshold.Adversary (onBytes T K G) Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
    0 < (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt
      (fun a g => (forgedHere a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) [])) A := by
  obtain ⟨G, T, K, g, f, l, a, ok, sz, fl, y, my, -, w⟩ := won
  refine ⟨G, T, K, fun _ => (fun _ => a) <$> sending T K l, ok, sz, fl, ?_⟩
  rw [Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (support' (tableAt g f 0)) (MoulinMajority.Witness.walk_of_mem_fixed (tableAt g f 0) _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [Hop.fixed_map, Model.game, Hop.fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, y.2), ?_, ?_⟩, by simp⟩
  · rw [Model.play, Hop.fixed_bind] at my ⊢
    obtain ⟨s, ms, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    refine (PMF.mem_support_bind_iff ..).2 ⟨s, ms, ?_⟩
    dsimp only at my ⊢
    rw [MoulinMajority.Threshold.serve_map', Hop.fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩
  · have := eval_mem (tableAt g f 0) ((forgedHere a (RealKem.plain (asRead y.2))).via (T.oracle (fun _ => []) []))
    rwa [eq_true w] at this
end MoulinMajority.Sealed.OnBytes.Keys.Making.Seen
namespace MoulinMajority.Sealed.OnBytes.Keys
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (holding types)
variable {G : Setup} {W : Wire G}
theorem level_four (w : Log (layered W)) (key : KeyInfo) (msg : Bytes) (bad : ∀ j, w.Corrupt j ↔ j ∈ G.corrupt) (e : ExcusedHere w key msg) :
    ∃ k, Stored w k ∧ (k.rho, k.t) = (key.rho, key.t) ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4 := by
  obtain ⟨k, S, ts, s, -, p, a, b, c⟩ := e
  have hon (h) (j : Party G) : (model W).Honest w h j ↔ j ∉ G.corrupt := by
    simp [Model.Honest, Log.Party, model, Model.static, bad]
  refine ⟨k, s, p, ⟨holding G Unit (formOf W).level [k] k, S, msg, .attempts ts⟩, ⟨rfl, rfl⟩, ?_, fun j m u => c j (mem_sdiff.2 ⟨m, (hon _ j).1 u⟩), by simp⟩
  refine b.trans (card_le_card fun j m => mem_filter.2 ⟨?_, ?_⟩)
  · have := a m; simp [Setup.members] at this; simp [holding, this]
  · by_cases x : j ∈ G.corrupt
    · exact .inr fun u => (hon _ j).1 u x
    · exact .inl (c j (mem_sdiff.2 ⟨m, x⟩))
end MoulinMajority.Sealed.OnBytes.Keys
