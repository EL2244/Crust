import Nunatak.Whole.Bytes.Proof.Split
import Nunatak.Whole.Witness.Play
import Nunatak.Engine.Keygen.Witness.Wire
/-! # The game of the whole over bytes can be played, won and lost

These are the witnesses of `Whole.Witness.Play`, over key generation's byte game. A forger plays the corrupt party of one run of
key generation as the protocol says, carries all bytes unchanged and names that run. With no ask of the batches and no bound on
its work, it outputs a valid signature and wins. With a signature that holds too many hints it loses, so the game is not won by
the honest parties' shares or bytes alone. Beside the game, as the dealer or a signer of one batch, the corrupt party follows the protocol on its own share and
pair keys and carries the bytes: the batch is delivered through the hand-over, and it gives a signature if the values of the
seeds pass. These three hold but for the failures of ML-KEM. A forger that opens a run before it names it loses.

**What is left out.** That the values of some seeds pass is shown for seeds as records (`Engine.Witness.Reaches`), and not for
bytes of a function in place of KMAC. -/
noncomputable section
namespace Nunatak.Whole.Bytes.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (H : Bytes → Out) (expandA : Rho → Mat)
  (C : Engine.Wire.Code F M L)

/-- The ten rounds of one run, with the corrupt party played as the protocol says on the given draws. They give its state. -/
def rounds (roles : Roles) (fresh : Str32) (coins : Party → κ.Coins) : ByteProg G κ L (PState G κ) :=
  (·.1) <$> (List.range 10).foldlM (fun s _ => Keygen.Wire.Witness.controlRound D nm Mac prf c expandA coins s)
    ((PState.init c roles fresh : PState G κ), fun _ _ => none)
/-- One run of key generation, with the corrupt party played as the protocol says. It gives that party's last state. -/
def follow (roles : Roles) : RunProg G κ L L' (PState G κ) := do
  let fresh ← sample (unif Str32)
  let coins ← sample (unif (Party → κ.Coins))
  let _ ← askRun (.start roles)
  (rounds c D nm Mac prf expandA roles fresh coins).via fun y => call (R := RunReply G κ L L') (.inl y)
/-- The forger that follows key generation, names its run, and outputs the signature `out` of the public key on the empty
message. -/
def follower (roles : Roles) (out : Nunatak.Key → Sig) : Forger (wired G κ L L') F M (.plain H expandA) :=
  ⟨Unit, (fun _ => (0, ())) <$> follow c D nm Mac prf expandA roles, fun _ pk _ => pure ([], out pk)⟩

/-! ## The end of an honest run -/
/-- The game holds one run, all three parties kept shares that agree, and the two holders of each pair key hold one value. -/
def Ended (own : PState G κ) (s : List (Keygen.Run G κ (Both L L'))) : Prop :=
  ∃ (r : Keygen.Run G κ (Both L L')) (key : Party → PairKey),
  s = [r] ∧ AgreeShares expandA (fun i => if i = c then own.kept else (r.party i).kept) ∧ (∀ p ≠ c, own.keys p = key p) ∧
    ∀ i ≠ c, (r.party i).stage = 10 ∧ ∀ p ≠ i, (r.party i).keys p = key p
section Run
open Honest Control
theorem keyed_rounds {w : Setup G κ (Raw L × Keygen.Wire.Link L')} {c : Party}
    {g : (x : Keygen.Call G κ ⊕ Empty) → Two Keygen.Call.Reply (fun e => e.elim) x}
    (hw : w.Good) (hg : ∀ x, g (.inl x) = w.g x) (l : List ℕ) {n : ℕ} (hn : n + l.length = 10) {s : Stand G κ}
    {r : Keygen.Run G κ (Both L L')} {cs : PState G κ × Keygen.Wire.Witness.Travel G κ}
    (h : Keygen.Wire.Witness.At D nm Mac w c n s r cs) (f : Fine w n s)
    (e : Keygen.Wire.Witness.Leads w l.length n s) (k : Whole.Witness.Keyed w n s) :
    ∃ r' cs' s', result g ((l.foldlM (fun s _ => Keygen.Wire.Witness.controlRound D nm Mac w.F c w.expandA (w.coins c) s) cs).serve
      (Keygen.Wire.host D nm Mac w.F c w.expandA (fun _ => .real) fun _ => .byRecord) [r]) = some (cs', [r']) ∧
      Keygen.Wire.Witness.At D nm Mac w c 10 s' r' cs' ∧
      Keygen.Agree w.expandA s'.1 ∧ Fine w 10 s' ∧ Whole.Witness.Keyed w 10 s' := by
  induction l generalizing n s r cs with
  | nil => obtain rfl : n = 10 := hn; exact ⟨r, cs, s, rfl, h, e, f, k⟩
  | cons a l ih =>
    obtain ⟨hself, rd, s', e₁, f', e₂⟩ := e
    rw [List.length_cons] at hn
    obtain ⟨r', cs', d, h'⟩ := Keygen.Wire.Witness.round hg (by omega) h f hself rd e₁ f'
    rw [List.foldlM_cons, serve_seq, result_seq, d, Option.bind_some]
    exact ih (by omega) h' f' e₂ (k.step hw f e₁)
theorem rounds_end {roles : Roles} (g : (x : Keygen.Call G κ ⊕ Empty) → Two Keygen.Call.Reply (fun e => e.elim) x) (fr : Str32)
    (co : Party → κ.Coins) (fresh : Party → Str32) (coins : Party → Party → κ.Coins) (key : Str32)
    (hg : Setup.Good ⟨prf, expandA, fun x => g (.inl x), update coins c co, update fresh c fr, roles⟩) :
    ∃ own s, result g ((rounds c D nm Mac prf expandA roles fr co).serve
      (Keygen.Wire.host D nm Mac prf c expandA (fun _ => .real) fun _ => .byRecord)
      [Control.started roles fresh coins key]) = some (own, s) ∧ Ended c expandA own s := by
  set w : Setup G κ (Raw L × Keygen.Wire.Link L') := ⟨prf, expandA, fun x => g (.inl x), update coins c co, update fresh c fr, roles⟩ with hw
  have h : Keygen.Wire.Witness.At D nm Mac w c 0 (start w) (Control.started roles fresh coins key) (PState.init c roles fr, fun _ _ => none) :=
    ⟨fun i hi => (update_of_ne hi _ _).symm, fun i hi => congrArg (PState.init i roles) (update_of_ne hi _ _).symm,
      fun _ _ _ => rfl, congrArg (PState.init c roles) (update_self c fr fresh).symm, fun _ _ _ => rfl⟩
  obtain ⟨r, cs, s, e, h', ha, f, k⟩ := keyed_rounds D nm Mac (w := w) (g := g) hg (fun _ => rfl) (List.range 10) rfl h fine_start
    (Keygen.Wire.Witness.leads hg) (.inl ⟨rfl, rfl⟩)
  rw [show w.coins c = co from update_self ..] at e
  have k' : ∀ i, ∀ p ≠ i, (s.1 i).keys p = w.key p := by
    rcases k with k | k | k | k
    exacts [absurd k.1 (by decide), absurd k.1 (by decide), absurd k.1 (by decide), k.2]
  refine ⟨cs.1, [r], ?_, r, w.key, rfl, ?_, fun p hp => h'.own ▸ k' c p hp, fun i hi => ?_⟩
  · rw [rounds, serve_map, result_map]
    exact congrArg (Option.map _) e
  · refine (congrArg (AgreeShares expandA) (funext fun i => ?_)).mpr ha
    split
    · next e => rw [h'.own, e]
    · next e => rw [h'.party i e]
  · rw [h'.party i hi]; exact ⟨(f i).1, k' i⟩
/-- What holds on every path after an honest run that ended holds but for the failures of ML-KEM. -/
theorem follow_then (roles : Roles) (next : PState G κ → RunProg G κ L L' Prop)
    (h : ∀ own s, Ended c expandA own s → Leaves (·.1) ((next own).serve (realRuns c D nm Mac prf expandA) s)) :
    1 - 3 * κ.fails ≤ Whole.Bytes.realPr c D nm Mac prf expandA (follow c D nm Mac prf expandA roles >>= next) := by
  set A := Prod.fst <$> (follow c D nm Mac prf expandA roles >>= next).serve (realRuns c D nm Mac prf expandA) [] with hA
  have bad : (Env.random Keygen.Call.law).law (Not <$> A) True ≤ 3 * mean (unif (κ.Coins × κ.Coins)) fun c => ind (Fails κ c) := by
    refine le_trans ?_ (mean_bad κ)
    rw [← mean_update c, ← mean_ind_true, Env.law_map, mean_map]
    let k : (x : Keygen.Call G κ ⊕ Empty) → Prog (Keygen.Call G κ) Keygen.Call.Reply (Two Keygen.Call.Reply (fun e => e.elim) x) :=
      fun | .inl x => call x | .inr e => e.elim
    have e : A = sample (unif Str32) >>= fun fr => sample (unif (Party → κ.Coins)) >>= fun co =>
        sample (unif (Party → Str32)) >>= fun fresh => sample (unif (Party → Party → κ.Coins)) >>= fun coins =>
          sample (unif Str32) >>= fun key => ((rounds c D nm Mac prf expandA roles fr co).serve
            (Keygen.Wire.host D nm Mac prf c expandA (fun _ => .real) fun _ => .byRecord)
            [Control.started roles fresh coins key]).via k >>= fun r => Prod.fst <$> (next r.1).serve (realRuns c D nm Mac prf expandA) r.2 := by
      simp only [hA, follow, LawfulMonad.bind_assoc, serve_seq, serve_sample, _root_.bind_map_left, _root_.map_bind, serve_via, serve_call, via_serve]
      rfl
    rw [e, Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fr _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun co _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fresh _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun coins _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_le _ fun key _ => mean_le _ fun P hP => ind_mono fun hn => ?_
    by_contra hg
    rw [Env.law_random] at hP
    obtain ⟨g, -, hP⟩ := lazy_support _ _ _ hP
    obtain ⟨own, s, e₁, h₁⟩ := rounds_end c D nm Mac prf expandA (roles := roles) (fun x => match x with | .inl x => g x | .inr e => e.elim)
      fr co fresh coins key fun i j hij => not_not.1 fun hne => hg ⟨i, j, hij, hne⟩
    rw [fixed_seq, fixed_via g (fun x => match x with | .inl x => g x | .inr e => e.elim) k (by rintro (x | ⟨⟨⟩⟩); rfl),
      fixed_of_result _ _ e₁, PMF.pure_bind] at hP
    exact hn (Whole.Witness.fixed_leaves g (P := id) (leaves_map _ (h own s h₁)) P hP)
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (mean_ind_ne_top _ _)) bad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h₁
  have h₂ := (Env.random Keygen.Call.law).pr_not A
  have : (Env.random Keygen.Call.law).Pr (Not <$> A) ≤ 3 * κ.fails := h₁
  rw [Whole.Bytes.realPr]
  linarith
end Run
/-- What the reads of the hand-over give at the end of an honest run. -/
theorem ended_reads {own : PState G κ} {s} (h : Ended (L := L) (L' := L') c expandA own s) : ∃ u v w, Agree c expandA u v ∧ own.kept = some w ∧
    w.key = u.key ∧ (∀ p ≠ c, w.pieces p = piecesOf c u v p) ∧
    ((wired G κ L L').share 0 (c + 1)).serve (realRuns c D nm Mac prf expandA) s = pure (some u, s) ∧
    ((wired G κ L L').share 0 (c + 2)).serve (realRuns c D nm Mac prf expandA) s = pure (some v, s) ∧
    (∃ keys, (∀ p ≠ c, keys p = own.keys p) ∧
      (pairKeys (X := wired G κ L L') c 0).serve (realRuns c D nm Mac prf expandA) s = pure (keys, s)) ∧
    ∃ k, ∀ i ≠ c, i = c + 1 ∨ i = c + 2 → ∀ x,
      ((wired G κ L L').bytes 0 i c x).serve (realRuns c D nm Mac prf expandA) s = pure (some (prf k (.inl x)).1.1, s) := by
  obtain ⟨r, key, rfl, ha, ho, hr⟩ := h
  have h1 : c + 1 ≠ c := by simp
  have h2 : c + 2 ≠ c := (by decide : ∀ c : Party, c + 2 ≠ c) c
  obtain ⟨u, v, hu, hv, ag, w, hw, hk, hp⟩ := Whole.Witness.agree_of c expandA ha
  simp only [if_neg h1, if_neg h2, if_true] at hu hv hw
  have link : ∀ i ≠ c, ((wired G κ L L').link 0 i).serve (realRuns c D nm Mac prf expandA) [r] = pure (some (key (third i c)), [r]) :=
    fun i hi => by
      have t : third i c ≠ i := (by decide : ∀ c i : Party, i ≠ c → third i c ≠ i) c i hi
      simp only [askRun, serve_map, serve_call, realRuns, Keygen.Wire.host, Keygen.host, List.getElem?_cons_zero, Option.bind_some, linkOf, ne_eq, hi,
        not_false_iff, (hr i hi).1, true_and, via_pure, map_pure, (hr i hi).2 _ t]
      rfl
  refine ⟨u, v, w, ag, hw, hk, hp, ?_, ?_, ⟨fun p => if p = c + 1 then key (third (c + 2) c) else key (third (c + 1) c),
    fun p hp => ?_, ?_⟩, key c, fun i hi hi' x => ?_⟩
  · simp only [askRun, serve_call, realRuns, Keygen.Wire.host, Keygen.host, if_neg h1, List.getElem?_cons_zero, Option.bind_some, hu, via_pure]
  · simp only [askRun, serve_call, realRuns, Keygen.Wire.host, Keygen.host, if_neg h2, List.getElem?_cons_zero, Option.bind_some, hv, via_pure]
  · rw [ho p hp]
    have := (by decide : ∀ c p : Party, p ≠ c → (if p = c + 1 then third (c + 2) c else third (c + 1) c) = p) c p hp
    exact (apply_ite key ..).symm.trans (congrArg key this)
  · simp only [pairKeys, serve_seq, link _ h1, link _ h2, pure_bind, serve_pure]
    congr 2; funext p; split <;> rfl
  · have hk : (r.party i).kept.isNone = false := by rcases hi' with rfl | rfl <;> simp [hu, hv]
    simp only [askRun, serve_call, realRuns, Keygen.Wire.host, Keygen.host, List.getElem?_cons_zero, hi, hi.symm, hk, Bool.false_eq_true, or_self, if_false, if_true,
      (hr i hi).2 c hi.symm]
    rfl

/-! ## Won and lost with no batch -/
variable [EarlyRule]
/-- At the end of an honest run, a forger with no batch wins exactly if its signature is valid. -/
theorem after_ended (strong : Bool) (out : Nunatak.Key → Sig) {own : PState G κ} {s} (h : Ended (L := L) (L' := L') c expandA own s) :
    ∃ u v, Agree c expandA u v ∧ (after (X := wired G κ L L') c e e' Fw H expandA C strong 0 fun pk _ => pure ([], out pk)).serve
      (realRuns c D nm Mac prf expandA) s = pure (verdict H (.of u.key.1 u.key.2) [] (out u.key), s) := by
  obtain ⟨u, v, w, ag, -, -, -, r1, r2, ⟨keys, -, r3⟩, k, r4⟩ := ended_reads c D nm Mac prf expandA h
  have h1 : c + 1 ≠ c := by simp
  have h2 : c + 2 ≠ c := (by decide : ∀ c : Party, c + 2 ≠ c) c
  have e₁ := Whole.batches_shut (RO := RunReply G κ L L') c Fw H expandA C u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) keys
    (pure ([], out u.key) : Prog Empty (fun _ => Unit) (Bytes × Sig))
  refine ⟨u, v, ag, ?_⟩
  simp only [Whole.after_eq, serve_seq, r1, r2, pure_bind, if_pos ag, serve_map, handed, r3, r4 _ h1 (.inl rfl), r4 _ h2 (.inr rfl)]
  refine (congrArg (fun p => _ <$> (Prog.serve _ p _).serve _ s) e₁).trans ?_
  refine congrArg (fun P => Prog.ret (P, s)) ?_
  cases strong <;> simp [Whole.won]
omit [EarlyRule] in
theorem calls_elim {Q α β : Type} {R : Q → Type} {o : Q → Bool} (x : Option β) (a : Prog Q R α) (f : β → Prog Q R α)
    (ha : a.Calls o 0) (hf : ∀ y, (f y).Calls o 0) : (x.elim a f).Calls o 0 := by
  cases x
  exacts [ha, hf _]
omit [EarlyRule] in
theorem follow_blind (roles : Roles) {o : RunCall G κ L → Bool} (h₁ : ∀ y, o (.inl (.inl y)) = false)
    (h₂ : ∀ k i b t xs, o (.inl (.inr (.deliver k i b t xs))) = false) :
    (follow c D nm Mac prf expandA roles).Calls o (o (.inl (.inr (.start roles)))).toNat := by
  have own : ∀ {α : Type} (coins : Party → κ.Coins) (p : Prog (PCall G κ) PCall.Reply α),
      (p.via (Keygen.Wire.Witness.own (Yb := Raw L) prf coins)).Calls (fun y => o (.inl y)) 0 := fun coins p => by
    refine Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun x => ?_) (.none _ _)
    cases x
    · exact .call_zero (o := fun y => o (.inl y)) (h₁ _) _
    all_goals trivial
  have link : ∀ {α : Type} (coins : Party → κ.Coins) st ρ j v (p : Keygen.Wire.LProg G L' α),
      (p.via (Keygen.Wire.Witness.ownLink (Yb := Raw L) Mac prf c coins st ρ j v)).Calls (fun y => o (.inl y)) 0 := fun coins st ρ j v p => by
    refine Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun x => ?_) (.none _ _)
    cases x
    · trivial
    · trivial
    · exact own _ _
  have round : ∀ coins s, (Keygen.Wire.Witness.controlRound (κ := κ) D nm Mac prf c expandA coins s).Calls (fun y => o (.inl y)) 0 := fun coins ⟨st, z⟩ => by
    refine bind0 (.call_zero (o := fun y => o (.inl y)) (h₂ ..) 0) fun _ =>
      bind0 (.call_zero (o := fun y => o (.inl y)) (h₂ ..) 0) fun _ => bind0 (.ite trivial (link ..)) fun a =>
      bind0 (.ite trivial (link ..)) fun b => bind0 (calls_elim _ _ _ trivial fun _ => own _ _) fun y =>
      bind0 (calls_elim _ _ _ trivial fun _ => bind0 (link ..) fun _ => bind0 (link ..) fun _ => trivial) fun ⟨_, _⟩ => trivial
  have all : ∀ coins (l : List ℕ) s, (l.foldlM (fun s _ => Keygen.Wire.Witness.controlRound (κ := κ) D nm Mac prf c expandA coins s) s).Calls
      (fun y => o (.inl y)) 0 := fun coins l => by
    induction l with
    | nil => exact fun _ => trivial
    | cons a l ih => exact fun s => bind0 (round coins s) ih
  refine fun fr co => (Prog.Calls.call _).bind_le (b := 1 * 0) (fun _ => ?_) le_rfl
  exact (all co _ _).map.via fun y => by rw [one_mul]; exact Prog.Calls.call (o := o) _
theorem follower_outer (strong : Bool) (roles : Roles) (out) :
    outer c e e' Fw H expandA C strong Set.univ (follower (κ := κ) c D nm Mac prf H expandA roles out) = follow c D nm Mac prf expandA roles >>=
      fun _ => after (X := wired G κ L L') c e e' Fw H expandA C strong 0 fun pk _ => pure ([], out pk) := by
  have e₁ := serve_abs_clear (σ := Unit) (fun _ => ([] : List ℕ)) (Inv := fun _ => True) (h := fun x s => (·, s) <$> call x)
    (h' := fun x opened => (·, ((wired G κ L L').opens x).toList ++ opened) <$> guard (fun _ => False) x)
    (o := fun x => x matches .inr _ | .inl (.inr (.share ..)) | .inl (.inr (.batch ..))) (fun x s hx _ => ?_)
    (fun _ _ _ _ => leaves_all (fun _ => trivial) _)
    (follow_blind c D nm Mac prf expandA roles (fun _ => rfl) fun _ _ _ _ _ => rfl) (s := ()) trivial
  · rw [outer_eq, Forger.one, follower, serve_map, ← e₁, serve_still, via_self]
    simp only [bind_map_left, restOf, Set.mem_univ, List.not_mem_nil, not_false_iff, and_self, if_true]
    rfl
  · rcases x with (x | _ | _ | _ | _ | _) | _ <;> first | rfl | cases hx
/-- **The game can be won**: a forger with no bound on its work, one run of key generation and no ask of the batches wins, but
for the failures of ML-KEM. -/
theorem winnable (strong : Bool) (roles : Roles) : ∃ B : Forger (wired G κ L L') F M (.plain H expandA),
    Starts B 1 ∧ (∀ o, B.BatchCalls o 0) ∧ 1 - 3 * κ.fails ≤ chance c e e' Fw D nm Mac prf expandA H C strong Set.univ B := by
  let out (pk : Nunatak.Key) : Sig := epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  refine ⟨follower c D nm Mac prf H expandA roles out, (follow_blind c D nm Mac prf expandA roles (fun _ => rfl) fun _ _ _ _ _ => rfl).map,
    fun _ _ _ _ => trivial, ?_⟩
  rw [chance, follower_outer]
  refine follow_then c D nm Mac prf expandA roles _ fun own s h => ?_
  obtain ⟨u, v, ag, e₁⟩ := after_ended c e e' Fw D nm Mac prf H expandA C strong out h
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H u.key.1 (s := keyOf (piecesOf c u v)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  rw [e₁]
  refine epsilon_spec (p := fun σ => verdict H (.of u.key.1 u.key.2) [] σ) ⟨σ, ?_⟩
  rw [ag.2.2.2.2.2]
  exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))
/-- **The game can be lost**: the same forger with a signature that sets every hint wins only by the failures of ML-KEM. So the
honest parties' shares agree, and so do their bytes under the pair key that they share. -/
theorem losable (strong : Bool) (roles : Roles) : chance c e e' Fw D nm Mac prf expandA H C strong Set.univ
    (follower (κ := κ) c D nm Mac prf H expandA roles fun _ => ⟨[], 0, fun _ => true⟩) ≤ 3 * κ.fails := by
  have h := follow_then (κ := κ) c D nm Mac prf expandA roles (fun _ => Not <$> after (X := wired G κ L L') c e e' Fw H expandA C strong 0
    fun pk _ => pure ([], ⟨[], 0, fun _ => true⟩)) fun own s h => ?_
  · rw [← _root_.map_bind, Whole.Bytes.realPr, serve_map, Functor.map_map, ← Functor.map_map Prod.fst Not, Env.pr_not] at h
    rw [chance, follower_outer, Whole.Bytes.realPr]
    linarith
  obtain ⟨u, v, -, e₁⟩ := after_ended c e e' Fw D nm Mac prf H expandA C strong (fun _ => ⟨[], 0, fun _ => true⟩) h
  rw [serve_map, e₁]
  intro hp
  have e₂ : (_ ∧ weight (fun _ => true) ≤ 55) = _ :=
    Prog.ret.inj (accepts_pure (Q := Empty) (R := fun _ => Unit) H (.of u.key.1 u.key.2) [] ⟨[], 0, fun _ => true⟩)
  have := (e₂ ▸ hp : _ ∧ weight (fun _ => true) ≤ 55).2
  simp [weight] at this
/-- **An opened run is lost**: a forger that opens run 0 at some point of its first stage and then names it never wins, whatever
else it does. -/
theorem opened_lost (strong : Bool) (J : Set ℕ) {τ σ : Type} (p₀ : RunProg G κ L L' τ)
    (p : τ → Option (Keygen.Run G κ (Both L L')) → RunProg G κ L L' σ) (rest) :
    chance c e e' Fw D nm Mac prf expandA H C strong J
      ⟨σ, p₀ >>= fun t => call (R := RunReply G κ L L') (.inr 0) >>= fun r => (0, ·) <$> p t r, rest⟩ = 0 := by
  refine le_antisymm ((Prog.Below.pr (below_of_leaves (P := False).2 (leaves_map _ (leaves_served ?_ _ _))) _).trans_eq
    (by simp [Env.Pr, Env.law_pure])) (Env.pr_nonneg _ _)
  rw [outer_eq, Forger.one, serve_seq, LawfulMonad.bind_assoc]
  refine leaves_bind (any_leaves _) fun t _ => ?_
  rw [serve_seq, serve_call, LawfulMonad.bind_assoc, _root_.bind_map_left]
  refine leaves_bind (any_leaves _) fun r _ => ?_
  rw [serve_map, _root_.bind_map_left]
  refine leaves_bind (leaves_serve (Inv := (0 ∈ ·)) (fun x S hS => leaves_map _ (leaves_all
    (P := fun _ => 0 ∈ ((wired G κ L L').opens x).toList ++ S) (fun _ => List.mem_append_right _ hS) _)) _ (by simp)) fun r hr => ?_
  rw [restOf, if_neg fun h => h.2 hr]
  exact not_false

/-! ## One batch as bytes, and a signature -/
section Batch
open Whole.Witness Delivery
/-- The batches after an honest run read the honest pair's bytes from one function. -/
theorem handed_on {α : Type} {P : α × List (Bytes × Option Sig) → Prop} {s} {u v : Share} {keys} {y : Sid → Raw L}
    (r3 : (pairKeys (X := wired G κ L L') c 0).serve (realRuns c D nm Mac prf expandA) s = pure (keys, s))
    (r4 : ∀ x, ((wired G κ L L').bytes 0 (c + 1) c x).serve (realRuns c D nm Mac prf expandA) s = pure (some (y x), s))
    (r5 : ∀ x, ((wired G κ L L').bytes 0 (c + 2) c x).serve (realRuns c D nm Mac prf expandA) s = pure (some (y x), s))
    (q : Prog (BatchCall F M (.plain H expandA)) (BatchReply F M _) α)
    (h : ∀ o Hh, On o (fun r => P (r.1, r.2.1.2.proto.log)) (q.serve (Engine.Wire.Carried.fixedHost (.plain H expandA) C (corrupt c) Fw
      u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) keys (fun _ x => Labels.seedOf e e' (Labels.streamsOf (y x).1)) Hh
        fun p x => if p = c then (y x).2 else (Fw (keys p) x).2) ((RState.init F M, RandState.init), False))) :
    Leaves (fun r => P (r.1.1.1, r.1.1.2.1) ∧ r.2 = s) ((handed (X := wired G κ L L') c e e' Fw H expandA C 0 u v
      (q.via fun x => call (R := Two (RunReply G κ L L') (BatchReply F M _)) (.inr x))).serve (realRuns c D nm Mac prf expandA) s) := by
  let fix : (x : Empty ⊕ Read) → Prog Empty (fun _ => Unit) (Two (fun _ => Unit) (Read.Reply F M L) x) := fun
    | .inl x => x.elim
    | .inr (.inl x) => pure (Labels.seedOf e e' (Labels.streamsOf (y x).1))
    | .inr (.inr x) => pure ((y x.1).2 x.2.1 x.2.2)
  have read : ∀ {β : Type} {Q : β → Prop} (Z : Prog (Empty ⊕ Read) (Two (fun _ => Unit) (Read.Reply F M L)) β) (f : Prop),
      Leaves Q (Z.via fix) → Leaves (fun r => Q r.1.1 ∧ r.2 = s) (((Prod.fst <$> Z.serve
        (beside (RO' := RunReply G κ L L') fun x (_ : Unit) => x.elim) ()).serve (pairRead (X := wired G κ L L') c e e' 0) f).serve
          (realRuns c D nm Mac prf expandA) s) := fun Z => by
    induction Z using Prog.induction_do with
    | hp a => exact fun f h => ⟨h, rfl⟩
    | hs β l k ih => exact fun f h b => ih b f (h b)
    | hc x k ih =>
      intro f h
      rcases x with x | x | ⟨x, i, j⟩
      · exact x.elim
      all_goals
        simp only [serve_seq, serve_call, beside, _root_.bind_map_left, _root_.map_bind, pairRead, r4, r5, pure_bind,
          LawfulMonad.bind_assoc]
        exact ih _ _ h
  have e₁ := batches_serve c Fw H expandA C (RO := fun _ : Empty => Unit) (RO' := RunReply G κ L L') (fun x (_ : Unit) => x.elim)
    u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) keys
    (q.via fun x => call (R := Two (fun _ : Empty => Unit) (BatchReply F M _)) (.inr x)) ()
  rw [serve_via] at e₁
  replace e₁ := e₁.trans (congrArg _ ((congrArg (Prod.fst <$> ·)
    (serve_still (fun x => call (R := Two (RunReply G κ L L') (BatchReply F M _)) (.inr x)) q ())).trans (by rw [Functor.map_map, id_map'])))
  simp only [handed, serve_seq, r3, r4, r5, pure_bind]
  rw [← e₁]
  refine read (Q := fun r : α × List (Bytes × Option Sig) × Prop => P (r.1, r.2.1)) _ _ ?_
  rw [batches_eq, Engine.Wire.via_aside, Engine.Wire.via_aside]
  refine leaves_aside _ fun o => (on_map o).2 (on_aside o _ (P := fun r : α × List (Bytes × Option Sig) × Prop => P (r.1, r.2.1)) _ _ fun Hh _ => ?_)
  rw [via_via, via_map, via_serve, serve_via]
  refine (on_map o).2 ((congrArg (fun K => On o _ (q.serve K _)) (funext fun x => funext fun ⟨⟨z, st⟩, f⟩ => ?_)).mpr (h o Hh))
  rw [serve_call, Engine.Wire.via_eq_serve]
  refine (congrArg (Prod.fst <$> ·) (Engine.Wire.host_serve C (hash := fun y => pure (Hh y)) (fun _ _ => rfl) (pad := fun p nm i j =>
    pure ((if p = c then (y nm).2 else (Fw (keys p) nm).2) i j)) (fun p nm i j t => ?_) (Engine.Wire.hook_via _ Fw _ _ _ _ _ _ _) _ _ _ x z st f)).trans ?_
  · split <;> rfl
  · rw [Functor.map_map]
    refine (id_map' _).trans ?_
    congr 2
    funext x
    rcases x with x | x
    exacts [x.elim, rfl]
/-- After key generation, the network runs one batch and the five steps on `msg` through the hand-over, and plays the corrupt
party in its role on its own share and pair keys. The answer: the batch was delivered, and if the values of the three seeds at
its name pass both tests under a whole challenge, the output is their signature, the stock verifier accepts it, and the log
holds it. -/
def batchAndSign (roles : Roles) (n : B32) (msg : Bytes) (own : PState G κ) : RunProg G κ L L' Prop := do
  let some u ← (wired G κ L L').share 0 (c + 1) | pure False
  let some v ← (wired G κ L L').share 0 (c + 2) | pure False
  let some w := own.kept | pure False
  let net := errandAt C (.plain H expandA) (corrupt c) Fw w.key w.pieces own.keys roles n msg
  let ((r, log, _), _) ← handed (X := wired G κ L L') c e e' Fw H expandA C 0 u v
    (net.via fun x => call (R := Two (RunReply G κ L L') (BatchReply F M _)) (.inr x))
  let some (sd, true) := r.1 | pure False
  let some y ← (wired G κ L L').bytes 0 (c + 1) c sd | pure False
  let seed (K : Piece) := if roles (lacking K) = c then Labels.seedOf e e' (Labels.streamsOf y.1)
    else seedOf F M (Engine.Wire.seeds Fw) own.keys roles K sd
  let X (K : Piece) := (seed K).nonce 0
  let P (K : Piece) := (seed K).attempt 0
  let s := keyOf (piecesOf c u v)
  pure (∀ J σ, PassesBoth ‹EarlyRule› H u.key.1 s (piecesOf c u v) roles J X P msg σ →
    Protocol.Whole (cOf H (fixedMu H (.of u.key.1 u.key.2) msg) (highBitsOf u.key.1.2 X P)) →
    r.2 = some σ ∧ verdict H (.of u.key.1 u.key.2) msg σ ∧ (msg, some σ) ∈ log)
/-- **A batch runs as bytes on a key generated over bytes, and signs.** For each corrupt party and all roles of key generation and of the
batch, with the corrupt party following the protocol as dealer or as either signer, the batch is delivered through the
hand-over and gives the signature if the seeds' values pass, but for the failures of ML-KEM. The batch runs beside the game: `batchAndSign` is no forger, since
it reads the shares and bytes to state its result. The claim leaves out the chance
that the values pass, slips and faults. -/
theorem delivers (first roles : Roles) (n : B32) (msg : Bytes) : 1 - 3 * κ.fails ≤ Bytes.realPr c D nm Mac prf expandA
    (follow (κ := κ) c D nm Mac prf expandA first >>= batchAndSign c e e' Fw H expandA C roles n msg) := by
  refine follow_then _ D nm Mac prf expandA first _ fun own s h => ?_
  obtain ⟨u, v, w, ag, hw, hk, hp, r1, r2, ⟨keys, hkeys, r3⟩, k, r4⟩ := ended_reads _ D nm Mac prf expandA h
  have h1 : c + 1 ≠ c := by simp
  have h2 : c + 2 ≠ c := (by decide : ∀ c : Party, c + 2 ≠ c) _
  let mark : Party → PairKey := fun p => Pi.single ⟨p.val, by omega⟩ 1
  have inj : Injective mark := fun p p' h => by
    by_contra ne
    have := congrFun h ⟨p.val, by omega⟩
    rw [show mark p _ = 1 from Pi.single_eq_same .., show mark p' _ = 0 from
      Pi.single_eq_of_ne (fun e => ne (Fin.ext (Fin.mk.inj e))) _] at this
    exact one_ne_zero this
  let SC (x : Sid) := Labels.seedOf e e' (Labels.streamsOf (prf k (.inl x)).1.1.1)
  let G' : Ctx F M := ⟨corrupt c, u.key.1, keyOf (piecesOf c u v), piecesOf c u v,
    fun x => if invFun mark x = c then SC else Engine.Wire.seeds Fw (keys (invFun mark x)), mark⟩
  have at' : ∀ p, G'.Fpr (G'.key p) = if p = c then SC else Engine.Wire.seeds Fw (keys p) := fun p => by
    simp only [G', leftInverse_invFun inj p]
  have hid : ∀ p, hiddenKey (corrupt c) p ↔ p = c := fun p => ⟨fun h => h rfl, fun h _ => h⟩
  have pk : u.key = (u.key.1, image u.key.1.2 (keyOf (piecesOf c u v))) := Prod.ext rfl ag.2.2.2.2.2
  simp only [batchAndSign, serve_seq, r1, r2, pure_bind, hw, hk]
  refine leaves_bind (handed_on _ e e' Fw D nm Mac prf H expandA C r3 (r4 _ h1 (.inl rfl)) (r4 _ h2 (.inr rfl)) _
    (P := fun r => ∃ sd, r.1.1 = some (sd, true) ∧ Engine.Wire.Carried.Signs G' roles msg H expandA sd r.1.2 r.2) fun o Hh => ?_) ?_
  · rw [pk]
    refine on_errandAt (G := G') C Hh _ o ag.2.2.2.1 ag.2.2.2.2.1 (Prod.ext (modq_centred _).symm (modq_centred _).symm)
      (fun p hp' => ?_) (fun p hp' => hp p fun e => hp' ((hid p).2 e)) n False fun p sd => ?_
    · have ne : p ≠ c := fun e => hp' ((hid p).2 e)
      rw [at', if_neg ne, ← hkeys p ne]
      exact funext fun s => Prod.ext rfl (if_neg ne).symm
    · rw [at']
      by_cases e : p = c
      · rw [if_pos e, if_pos ((hid p).2 e)]
      · rw [if_neg e, if_neg fun h => e ((hid p).1 h)]
  · rintro ⟨⟨⟨⟨_, out⟩, log, _⟩, _⟩, _⟩ ⟨⟨sd, rfl, hs⟩, rfl⟩
    simp only [serve_seq, r4 _ h1 (.inl rfl), pure_bind, serve_pure]
    have seeds : ∀ K, (if roles (lacking K) = c then SC sd else seedOf F M (Engine.Wire.seeds Fw) own.keys roles K sd) =
        seedOf F M G'.Fpr G'.key roles K sd := fun K => by
      rw [seedOf, seedOf, at']
      split
      · rfl
      · next ne => rw [hkeys _ ne]
    intro J σ a b
    simp only [SC] at seeds
    simp only [seeds] at a b
    obtain ⟨e₁, e₂, e₃⟩ := hs J σ a (ag.2.2.2.2.2 ▸ b)
    refine ⟨e₁, ?_, e₃⟩
    rw [ag.2.2.2.2.2]
    exact of_eq_true (Prog.ret.inj ((accepts_pure (R := fun _ : Empty => Unit) H _ msg σ).symm.trans e₂))
end Batch
end Nunatak.Whole.Bytes.Witness
