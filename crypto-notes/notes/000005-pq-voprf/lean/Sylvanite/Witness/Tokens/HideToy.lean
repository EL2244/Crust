import Sylvanite.Proof.Math.Tokens.HideHop
import Sylvanite.Proof.Math.Tokens.AuthRound
import Sylvanite.Proof.Math.Final.ClientLim
/-! The game `hideAdv`, on the model, is won against a scheme whose Blind leaks its inputs. -/
open ENNReal
namespace Sylvanite.Tok.Hide.Toy
open Client Final Final.Model Final.Scheme Pub Final.Cl Vault
attribute [local irreducible] sha256

abbrev NoR : Empty → Type := Empty.elim

noncomputable abbrev clear : Scheme Empty NoR (List Final.Bytes) where
  SK := Unit
  CK := Final.Bytes
  St := Unit
  nOut := 1
  out := PMF.pure []
  seed := PMF.pure []
  master := PMF.pure []
  derive _ _ := pure []
  keyGen _ := pure ([], none)
  secret _ := []
  ref _ := []
  blindEval _ _ _ := pure ([], none)
  evaluate _ _ _ := pure ([], none)
  verify _ _ _ _ := pure ([], false)
  upkeep _ := pure ([], none)
  reqId := id
  validate _ r := pure ([], r)
  shorten _ := pure (some [])
  stored _ r := pure ([], some r)
  cref := id
  blind _ _ xs := pure (xs, none)
  finalize _ _ := pure (([], none), ())
  fn _ _ _ _ := pure none

noncomputable abbrev M₀ : Model Empty NoR := fixed fun q => q.elim

def k₀ : Kind := kinds.head (by decide)
def key : Tok.Bytes := 3 :: List.replicate num(digestBytes) 0
def entry : Entry := ⟨0x5303, key, 0, 100⟩
def dir : Dir.Consistent := ⟨⟨[47#8], [entry]⟩, 0⟩
def host (b : Bool) : Tok.Bytes := [if b then 112#8 else 111#8]
def chal (b : Bool) : Challenge := ⟨0x5303, [105#8], [], host b⟩

variable {pd : ℕ → Tok.Bytes}

def cfg (pd) (b : Bool) : Cfg pd := ⟨k₀, [105#8], [105#8], [], [], none, [⟨host b, []⟩], 1, 0, 1, 1, false⟩

theorem entry_wf : entry.WF := ⟨⟨k₀, by decide, by decide⟩, by decide, by decide, by decide⟩

theorem cfg_ok (b) : ConfigOk (cfg pd b) := by
  constructor <;> simp [cfg, host, show k₀.tagged = false from rfl]
  all_goals decide +kernel

theorem adm : Adm (cfg pd false) (cfg pd true) := ⟨cfg_ok _, cfg_ok _, rfl, .cons rfl .nil, nofun⟩

def goal (b : Bool) : Plan := ⟨1, 5, 0, 7, none, [], sha256 (chal b).enc, []⟩
def plan (b : Bool) : Plan := ⟨1, 5, 0, 7, some entry, [105#8, 47#8], sha256 (chal b).enc, []⟩

theorem start_eq (b m) : (start (cfg pd b) m 1 [0#8] [] 5 : Next _ Tok.Bytes Tok.Bytes Tok.Bytes) =
    (m, .dueRead (goal b), .read 0) := by
  have : Client.plan (cfg pd b) 1 0 5 = goal b := by
    rw [Client.plan, show till _ _ = 7 by simp [till, begun, top, cfg]]; rfl
  rw [← this]; rfl

def text : Tok.Bytes := be 8 5 ++ dir.listed.json

theorem text_len : text.length ≤ 1000 := by decide +kernel

theorem list_eq : (lib pd).list text 0 5 = .ok dir := by
  have : readDirectory dir.listed.json = some dir.listed := readDirectory_json
    ⟨by decide, by decide, fun e he => List.mem_singleton.1 he ▸ entry_wf⟩ (by decide +kernel)
  have e : Dir.shipped dir.listed 0 = some dir := by decide +kernel
  rw [text, list_dated (by decide) (by decide)]; simp only [this, Option.elim, e, orElse]

theorem listed_eq (b) (m o w) : (listed (cfg pd b) m (goal b) o w text : Next _ Tok.Bytes Tok.Bytes Tok.Bytes) =
    (m, .dueSwap (plan b), .swap 0 o w) := by
  have hc : Dir.current dir 0x5303 5 = some entry := by decide
  have hu : requestUrl (cfg pd b) [47#8] = .ok [105#8, 47#8] := by simp [requestUrl, cfg]
  unfold listed
  rw [show (cfg pd b).window = 0 from rfl, show (goal b).now = 5 from rfl, list_eq]
  dsimp only
  rw [show dir.listed.uri = [47#8] from rfl, hu]
  dsimp only
  rw [show lasting (cfg pd b) (goal b) dir = some entry from by
    rw [lasting, show begun _ _ = 5 by simp [begun, cfg, goal]]; exact (congrArg _ hc).trans (by simp [goal, entry])]
  rfl

def ev (e : BEvent) : MHQ pd := .step 0 e none

def moves : List (MHQ pd) := .new (cfg pd false) (cfg pd true) 0 :: .start 0 1 ([0#8], []) 5 ::
  [BEvent.bytes [], .bytes text, .flag true, .bytes [], .bytes [], .bytes [], .flag true, .bytes [], .flag true, .flag true].map ev

/-- Plays the moves, lets Blind run, and looks for the second digest in the leakage. -/
noncomputable def script : List (MHQ pd) → MHAdv M₀ (List Final.Bytes) pd Bool
  | [] => (fun r => decide (∃ x ∈ r.1.flatten, (x.drop 34).take 32 = sha256 (chal true).enc)) <$>
      call (RG := MHQ.Ans _) (.step 0 (.flag true) none)
  | q :: qs => call q >>= fun _ => script qs

theorem leaves_bind {Q : Type} {R : Q → Type} {α β} (P : β → Prop) (c : Comp Q R α) (f : α → Comp Q R β) :
    Leaves P (c >>= f) ↔ Leaves (fun a => Leaves P (f a)) c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact forall_congr' ih
  | sample p k ih => exact forall_congr' ih
theorem leaves_pure {Q : Type} {R : Q → Type} {α} (P : α → Prop) (a) : Leaves P (.pure a : Comp Q R α) ↔ P a := Iff.rfl
theorem leaves_coin {Q : Type} {R : Q → Type} {α} (P : α → Prop) (p) :
    Leaves P (Comp.coin p : Comp Q R α) ↔ ∀ a, P a := Iff.rfl
theorem leaves_map {Q : Type} {R : Q → Type} {α β} (P : β → Prop) (c : Comp Q R α) (f : α → β) :
    Leaves P (f <$> c) ↔ Leaves (fun a => P (f a)) c := leaves_bind ..
theorem leaves_hon {α} (P : α → Prop) (c : Comp Empty NoR α) : Leaves P (hon c : M₀.Prog α) ↔ Leaves P c := by
  induction c with
  | pure a => rfl
  | query q => exact q.elim
  | sample p k ih => exact forall_congr' ih

noncomputable abbrev party (U : ℕ) (b : Bool) := realG (pd := pd) U (leftBe clear ⊤) k₀ b

def Rest (U : ℕ) (b : Bool) (qs : List (MHQ pd)) (s : BWorld pd × clear.Clients) : Prop :=
  Leaves (·.1 = b) (serve (party U b) (script qs) s)

theorem rest_cons (U b q qs s) : Rest (pd := pd) U b (q :: qs) s ↔ Leaves (fun o => Rest U b qs o.2) (party U b q s) := by
  rw [Rest, script, serve_bind, serve_call, leaves_bind, leaves_hon]; rfl

theorem facts (b) : (cfg pd b).kind = k₀ ∧ (cfg pd b).sealed = false ∧ (cfg pd b).failures = 1 ∧ (cfg pd b).count = 1 ∧
    k₀.value = 0x5303 ∧ k₀.outputs = 1 ∧ (plan b).op = 1 ∧ (plan b).now = 5 ∧ (plan b).key = some entry ∧
    (plan b).ext = [] ∧ (plan b).digest = sha256 (chal b).enc ∧ entry.key = key ∧ Rec.readTimes [] = some [] ∧
    text.length ≤ maxList ∧ Dir.entryOk entry = true ∧ entry.kind = 0x5303 ∧ key ≠ [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, text_len.trans (by decide), by decide, rfl, by decide⟩

theorem chunks_one (x : Fin 32 → Byte) : chunks (List.ofFn x) = [List.ofFn x] := by
  simp only [chunks, List.length_ofFn]; simp [List.take_of_length_le]

theorem digests_ne : sha256 (chal false).enc ≠ sha256 (chal true).enc := by rw [sha256_eq]; decide +kernel

attribute [local irreducible] text goal Client.start Client.listed cfg in
set_option maxHeartbeats 1000000 in
theorem wins (U) (hU : 32 ≤ U) (b) : Rest (pd := pd) U b moves (blank, {}) := by
  have hs : (if b then cfg pd true else cfg pd false) = cfg pd b := by cases b <;> rfl
  have ho : ∀ x : List Byte, x.length ≤ 32 → Pub.ofBytes U (some x) = .bytes x := fun x h => by
    simp [Pub.ofBytes, Option.filter, h.trans hU]
  simp only [moves, List.map, ev]
  iterate 12
      rw [rest_cons]
      unfold party
      simp [realG, ask, Action.bytes, leftBe, clients, leaves_pure, leaves_coin, leaves_map, leaves_bind, adm, hs,
        -List.ofFn_succ]
      simp [create, begin, after, apply, ask, blank, enter, Action.ends, Action.bytes, ho,
        BEvent.typed, BEvent.plain, BEvent.nonces, Client.step, orStop, Event.toFlag, Event.toBytes, haveKey,
        Event.toTimes, keyGet, facts (pd := pd) b, cfg_ok, start_eq, listed_eq, needKey, adm, hs, leaves_pure, leaves_coin, leaves_map, leaves_bind, hU,
        leftBe, clients, recent, inputs, chunks_one, -List.ofFn_succ]
  intro x
  rw [Rest, script, serve_map, serve_call, leaves_map, leaves_hon]
  simp [realG, ask, Action.bytes, leftBe, clients, leaves_map, leaves_pure, leaves_bind, inp, Inp.bytes,
    Inp.token, Token.input, -List.ofFn_succ]
  rw [← List.append_assoc, List.drop_left' (by simp [be]), show (plan b).digest = sha256 (chal b).enc from rfl,
    List.take_left' (Impl.Tok.length_sha256 _)]
  cases b
  · exact decide_eq_false digests_ne
  · exact decide_eq_true rfl

theorem leaves_run {Q : Type} {R : Q → Type} {α σ} {P : α → Prop} {c : Comp Q R α} (hc : Leaves P c)
    (h : ∀ q, σ → PMF (R q × σ)) (s) : ∀ o ∈ (c.run h s).support, P o.1 := by
  induction c generalizing s with
  | pure a => intro o ho; rw [(PMF.mem_support_pure_iff ..).1 ho]; exact hc
  | query q k ih => intro o ho; obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho; exact ih _ (hc _) _ o ho
  | sample p k ih => intro o ho; obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho; exact ih _ (hc _) _ o ho

theorem game_eq (U) (hU : 32 ≤ U) (b) :
    clear.withClients ⊤ (Prod.fst <$> wrap (hplain U k₀ b) (script (pd := pd) moves) blank) = PMF.pure b := by
  rw [flat_real, run_def, ← PMF.bind_const M₀.init (PMF.pure b)]
  congr 1; funext s
  rw [← PMF.map_const ((Prod.fst <$> serve (party U b) (script (pd := pd) moves) (blank, {})).run M₀.step s) b]
  exact map_congr_support _ (leaves_run ((leaves_map (· = b) _ Prod.fst).2 (wins U hU b)) _ s)

/-- The adversary tells the sides apart with certainty. -/
theorem hide_toy (U) (hU : 32 ≤ U) :
    adv (clear.withClients ⊤ (Prod.fst <$> wrap (hplain U k₀ false) (script (pd := pd) moves) blank))
      (clear.withClients ⊤ (Prod.fst <$> wrap (hplain U k₀ true) (script (pd := pd) moves) blank)) = 1 := by
  simp [game_eq U hU, adv]

/-- The scheme meets the hypothesis `Outs` of `hplain_eq`, since its Finalize returns no output. -/
theorem clear_outs (H) : Outs clear k₀.outputs H := fun _ _ _ _ _ h => by
  cases congrArg (·.1.2) ((PMF.mem_support_pure_iff ..).1 h)

end Sylvanite.Tok.Hide.Toy
