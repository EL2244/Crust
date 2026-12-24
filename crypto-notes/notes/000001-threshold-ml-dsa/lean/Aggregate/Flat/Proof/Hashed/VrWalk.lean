import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Flat.Proof.Hashed.Join
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.Reader.Run
import Aggregate.Outer.Proof.WordReading.Top
import Aggregate.Proof.Wp
import Digest.Ring

/-!
# An honest prover for the transcript of Vr: messages, draws and trees of rounds

The prover follows a strategy that survives run by run. For a message it writes words that read as the strategy's
message. For a run of draws it tries the nonces in turn, and keeps the first whose draws leave the strategy alive.
-/

noncomputable section
namespace Aggregate.Hashed.OnVr
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Reader
open Aggregate.Outer (keyCell)

/-- What the prover knows of the transcript: the link as the check has it, the proof's words after the block of
nonces, and its nonces with their widths. -/
structure Acc where
  link : Link
  body : List Word
  nonces : List (ℕ × ℕ)

/-- The cells of the keyed check: no key on the list of keys and the name, and the key elsewhere. -/
abbrev KCell : Type := Option (Fin 8 → Word) × Cell Srt
/-- A plan on these cells. -/
abbrev VPlan (O : Type) : Type 1 := Plan KCell Val O

/-- The word that a nonce absorbs, and the count of nonces to try. -/
def nonceWord (gv n : ℕ) : List Word := if gv = 0 then [] else [Fin.ofNat _ n]
@[inherit_doc nonceWord]
def triesOf (gv : ℕ) : ℕ := 2 ^ width gv

/-- Words that the reading `d` reads as `m`, if some do. -/
def wordsFor {M : Type} (d : Decode M) (m : M) : List Word :=
  if h : ∃ w, d.run w = m then List.ofFn h.choose else List.replicate d.w 0

theorem length_wordsFor {M : Type} (d : Decode M) (m : M) : (wordsFor d m).length = d.w := by
  unfold wordsFor; split <;> simp

theorem run_wordsFor {M : Type} {d : Decode M} {m : M} (h : ∃ w, d.run w = m) :
    d.run (fun i => (wordsFor d m).getD i 0) = m := by
  unfold wordsFor
  rw [dif_pos h]
  convert h.choose_spec using 2
  funext i
  simp [List.getD_eq_getElem]

/-- The link after the nonce `n` of a run with grinding value `gv`. -/
def withNonce (l : Link) (gv n : ℕ) : Link := { l with msg := l.msg ++ nonceWord gv n }

variable {O : Type}

/-- The prover absorbs words and writes them, or writes words that the check does not absorb. -/
def Acc.sent (acc : Acc) (w : List Word) : Acc := ⟨{ acc.link with msg := acc.link.msg ++ w }, acc.body ++ w, acc.nonces⟩
@[inherit_doc Acc.sent]
def Acc.hinted (acc : Acc) (w : List Word) : Acc := ⟨acc.link, acc.body ++ w, acc.nonces⟩
/-- The round ends under the nonce `i` with the value `u`. -/
def Acc.drawn (acc : Acc) (gv i : ℕ) (u : Val) (r : ℕ) : Acc :=
  ⟨(withNonce acc.link gv i).closed u r, acc.body, acc.nonces ++ (if gv = 0 then [] else [(width gv, i)])⟩

/-- A run of draws under a nonce of grinding value `gv`, read by `d`. A nonce is kept if the draws meet `good`. -/
def drawPlan (key : Fin 8 → Word) {C : Type} (acc : Acc) (gv : ℕ) (d : Decode C) (δ : ℚ) (good : C → Prop)
    (k : C → Acc → VPlan O) : VPlan O :=
  if hd : d.w ≤ 102 then
    .seek (triesOf gv) δ (fun i => keyCell key (withNonce acc.link gv i).next.last)
      (fun u => good (d.pad 102 hd fun j => u (Fin.natAdd 8 j)))
      fun i u => k (d.pad 102 hd fun j => u (Fin.natAdd 8 j)) (acc.drawn gv i u (8 + d.w))
  else .done none

/-- The prover along a tree of rounds and its steps, with the chances `ks` of its runs of draws. At the end it goes on
with `k`. -/
def walkPlan {A : Type} (key : Fin 8 → Word) (R : A → Prop) (k : A → Acc → VPlan O) :
    Prot A → List Step → List ℕ → List ℚ → Acc → VPlan O
  | .done (some a), _, _, _, acc => k a acc
  | .send M q, .msg (M := M') d :: ss, gs, ks, acc =>
    if h : M' = M ∧ ∃ m, SurvBy R ks (q m) then
      walkPlan key R k (q h.2.choose) ss gs ks (acc.sent (wordsFor d (cast h.1.symm h.2.choose)))
    else .done none
  | .chal C _ q, .draw (C := C') d :: ss, gv :: gs, δ :: ks, acc =>
    if h : C' = C then drawPlan key acc gv d δ (fun c => SurvBy R ks (q (cast h c)))
      fun c acc => walkPlan key R k (q (cast h c)) ss gs ks acc
    else .done none
  | _, _, _, _, _ => .done none

/-! ## The check reads what the prover wrote -/

/-- The block holds the nonces `ns` from bit `tk` on, within its length. -/
def BlockOk (b : List Word) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | tk, (w, v) :: ns => tk + w ≤ 64 * b.length ∧ Nat.ofDigits (2 ^ 64) (b.map Fin.val) / 2 ^ tk % 2 ^ w = v ∧
      BlockOk b (tk + w) ns

/-- The sum of the widths. -/
def widths (ns : List (ℕ × ℕ)) : ℕ := (ns.map Prod.fst).sum

theorem widths_append (a b : List (ℕ × ℕ)) : widths (a ++ b) = widths a + widths b := by simp [widths]

theorem blockOk_append (b : List Word) : ∀ (tk : ℕ) (a c : List (ℕ × ℕ)),
    BlockOk b tk (a ++ c) ↔ BlockOk b tk a ∧ BlockOk b (tk + widths a) c
  | tk, [], c => by simp [BlockOk, widths]
  | tk, (w, v) :: a, c => by
    simp only [List.cons_append, BlockOk, blockOk_append b (tk + w) a c, widths, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc]
    tauto

/-- From `acc` to `acc'` the prover wrote words and `bits` bits of nonces. On them the step `a` gives `x`. -/
def Reads (D : Log) {A : Type} (a : Act A) (acc : Acc) (x : A) (acc' : Acc) (bits : ℕ) : Prop :=
  ∃ w ns, acc'.body = acc.body ++ w ∧ acc'.nonces = acc.nonces ++ ns ∧ widths ns = bits ∧ (∀ p ∈ ns, p.2 < 2 ^ p.1) ∧
    ∀ (t : Tx) (r : List Word), t.link = acc.link → t.rest = w ++ r → BlockOk t.block t.taken ns →
      ∃ t', Yields D a t x t' ∧ t'.link = acc'.link ∧ t'.rest = r ∧ t'.taken = t.taken + bits ∧ t'.block = t.block

variable {D : Log} {key : Fin 8 → Word} {L : KCell → Option Val} {π : O} {acc : Acc}

theorem Reads.bind {A B : Type} {a : Act A} {k : A → Act B} {x y acc₁ acc₂ b₁ b₂} (h₁ : Reads D a acc x acc₁ b₁)
    (h₂ : Reads D (k x) acc₁ y acc₂ b₂) : Reads D (a >>= k) acc y acc₂ (b₁ + b₂) := by
  obtain ⟨w₁, n₁, e₁, f₁, rfl, s₁, h₁⟩ := h₁
  obtain ⟨w₂, n₂, e₂, f₂, rfl, s₂, h₂⟩ := h₂
  refine ⟨w₁ ++ w₂, n₁ ++ n₂, by rw [e₂, e₁, List.append_assoc], by rw [f₂, f₁, List.append_assoc], widths_append _ _,
    List.forall_mem_append.2 ⟨s₁, s₂⟩, fun t r hl hr hb => ?_⟩
  rw [blockOk_append] at hb
  obtain ⟨t₁, y₁, l₁, r₁, k₁, c₁⟩ := h₁ t (w₂ ++ r) hl (by rw [hr, List.append_assoc]) hb.1
  obtain ⟨t₂, y₂, l₂, r₂, k₂, c₂⟩ := h₂ t₁ r l₁ r₁ (by rw [c₁, k₁]; exact hb.2)
  exact ⟨t₂, yields_bind.2 ⟨x, t₁, y₁, y₂⟩, l₂, r₂, by rw [k₂, k₁, Nat.add_assoc], c₂.trans c₁⟩

/-- A step that reads hints alone. -/
theorem reads_hint {A : Type} {a : Act A} {x : A} {w : List Word} (h : ∀ (t : Tx) r, t.rest = w ++ r →
    ∃ t', Yields D a t x t' ∧ (t'.link = t.link ∧ t'.block = t.block ∧ t'.taken = t.taken) ∧ t'.rest = r) :
    Reads D a acc x (acc.hinted w) 0 :=
  ⟨w, [], rfl, by simp [Acc.hinted], rfl, by simp, fun t r hl hr _ =>
    let ⟨t', y, m, e⟩ := h t r hr; ⟨t', y, m.1.trans hl, e, m.2.2, m.2.1⟩⟩

theorem reads_pure {A : Type} {x : A} : Reads D (pure x) acc x acc 0 :=
  ⟨[], [], by simp, by simp, rfl, by simp, fun t _ hl hr _ => ⟨t, yields_pure.2 ⟨rfl, rfl⟩, hl, hr, rfl, rfl⟩⟩

theorem reads_need {p : Prop} (h : p) : Reads D (need p) acc () acc 0 := by
  rw [need, if_pos h]; exact reads_pure

theorem reads_recv {M : Type} {d : Decode M} {m : M} (h : ∃ w, d.run w = m) :
    Reads D (recv d) acc m (acc.sent (wordsFor d m)) 0 := by
  refine ⟨wordsFor d m, [], rfl, by simp [Acc.sent], rfl, by simp, fun t r hl hr _ =>
    ⟨{ t with link.msg := t.link.msg ++ wordsFor d m, rest := r }, ?_, by simp [Acc.sent, hl], rfl, rfl, rfl⟩⟩
  have hw := length_wordsFor d m
  refine yields_bind.2 ⟨wordsFor d m, { t with rest := r },
    yields_hint.2 ⟨by simp [hr, hw], by simp [hr, ← hw], by simp [hr, ← hw]⟩, ?_⟩
  exact yields_bind.2 ⟨(), _, yields_absorb.2 rfl, yields_pure.2 ⟨(run_wordsFor h).symm, rfl⟩⟩

theorem yields_draws_of {C : Type} {gv i : ℕ} {d : Decode C} (hd : d.w ≤ 102) {t : Tx} {u : Val}
    (hi : gv ≠ 0 → t.taken + width gv ≤ 64 * t.block.length ∧
      Nat.ofDigits (2 ^ 64) (t.block.map Fin.val) / 2 ^ t.taken % 2 ^ width gv = i)
    (hu : D (withNonce t.link gv i).next.last = some u) :
    Yields D (draws gv d) t (d.pad 102 hd fun j => u (Fin.natAdd 8 j))
      { t with link := (withNonce t.link gv i).closed u (8 + d.w), taken := t.taken + width gv } := by
  refine yields_bind.2 ⟨(), { t with link := withNonce t.link gv i, taken := t.taken + width gv }, ?_, ?_⟩
  · unfold Yields nonce
    dsimp only
    rw [if_neg (fun h => by have := (hi h.1).1; omega)]
    refine yields_absorb.2 ?_
    by_cases g0 : gv = 0
    · simp [withNonce, nonceWord, g0]
    · have e := (hi g0).2
      simp only [withNonce, nonceWord, g0, if_false, e]
  · unfold Yields
    simp only [dif_pos hd]
    exact ⟨u, hu, rfl⟩

theorem draw_reads {C : Type} {gv : ℕ} {d : Decode C} {δ : ℚ} {good : C → Prop} {k : C → Acc → VPlan O}
    (h : (drawPlan key acc gv d δ good k).Reaches L π) : ∃ c acc', good c ∧ (k c acc').Reaches L π ∧
      Reads (fun c => L (keyCell key c)) (draws gv d) acc c acc' (width gv) := by
  by_cases hd : d.w ≤ 102
  swap
  · rw [drawPlan, dif_neg hd] at h; cases h
  rw [drawPlan, dif_pos hd] at h
  obtain ⟨i, hi, u, hu, hg, hk⟩ := h
  refine ⟨_, _, hg, hk, [], _, by simp [Acc.drawn], rfl, ?_, ?_, fun t r hl hr hb => ⟨_, yields_draws_of hd (i := i) (u := u)
    (fun g0 => ?_) (by rw [hl]; exact hu), by rw [hl]; rfl, hr, rfl, rfl⟩⟩
  · split_ifs with g0 <;> simp [widths, g0, width]
  · split_ifs
    · simp
    · simpa [triesOf] using hi
  · rw [if_neg g0] at hb
    exact ⟨hb.1, hb.2.1⟩

/-- **The check reads what the prover wrote,** along a tree of rounds. -/
theorem walk_reads {A : Type} {R : A → Prop} {k : A → Acc → VPlan O} :
    ∀ {p : Prot A} {ss : List Step} {gs : List ℕ} {ks : List ℚ} {acc : Acc}, Follows p ss → gs.length = rounds ss →
    (walkPlan key R k p ss gs ks acc).Reaches L π → ∃ a acc', (k a acc').Reaches L π ∧
      Reads (fun c => L (keyCell key c)) (walk p ss gs) acc a acc' (gs.map width).sum
  | .done none, _, _, _, _, _, _, h => by
    simp only [walkPlan, Plan.Reaches] at h
    cases h
  | .done (some a), ss, gs, ks, acc, hf, hg, h => by
    obtain rfl : ss = [] := hf
    obtain rfl : gs = [] := List.length_eq_zero_iff.1 hg
    exact ⟨a, acc, by simpa [walkPlan] using h, by rw [walk]; exact reads_pure⟩
  | .send M q, ss, gs, ks, acc, hf, hg, h => by
    obtain ⟨d, ss, rfl, hs, hf⟩ := follows_send_inv hf
    by_cases hx : ∃ m, SurvBy R ks (q m)
    · rw [walkPlan, dif_pos ⟨rfl, hx⟩] at h
      obtain ⟨a, acc', h1, h2⟩ := walk_reads (hf _) hg h
      refine ⟨a, acc', h1, ?_⟩
      rw [walk, dif_pos rfl, ← Nat.zero_add (List.sum _)]
      exact (reads_recv (hs _)).bind h2
    · rw [walkPlan, dif_neg (fun h => hx h.2)] at h
      cases h
  | .chal C μ q, ss, gs, ks, acc, hf, hg, h => by
    obtain ⟨d, ss, rfl, -, hf⟩ := follows_chal_inv hf
    rcases gs with _ | ⟨gv, gs⟩
    · cases h
    rcases ks with _ | ⟨δ, ks⟩
    · cases h
    rw [walkPlan, dif_pos rfl] at h
    obtain ⟨c, acc₁, -, h1, h2⟩ := draw_reads h
    obtain ⟨a, acc', h3, h4⟩ := walk_reads (hf _) (Nat.succ.inj hg) h1
    refine ⟨a, acc', h3, ?_⟩
    rw [walk, dif_pos rfl]
    exact h2.bind h4

/-! ## The chance of each search -/

/-- The chance that the verifier's draws leave the strategy alive, from uniform values of the hash. -/
theorem chance_sample {V : Type} [Fintype V] [Nonempty V] (good : V → Prop) :
    chance (do let v ← Common.sample (Common.unif V); pure (good v)) = (Pr (PMF.uniformOfFintype V) {v | good v}).toReal := by
  rw [Aggregate.chance_eq]
  congr 1

/-- The words of a draw are uniform when the value is. -/
theorem map_stream {C : Type} (d : Decode C) (hd : d.w ≤ 102) :
    (PMF.uniformOfFintype Val).map (fun u => d.pad 102 hd fun j => u (Fin.natAdd 8 j)) =
      (PMF.uniformOfFintype (Fin d.w → Word)).map d.run := by
  have key : (PMF.uniformOfFintype Val).map (fun u (i : Fin d.w) => u (Fin.natAdd 8 (Fin.castLE hd i))) =
      PMF.uniformOfFintype (Fin d.w → Word) :=
    StreamProof.keeps_restrict (fun a b e => Fin.castLE_injective hd (Fin.natAdd_injective _ _ e))
  rw [← key, PMF.map_comp]
  rfl

/-- The chance that some search of the runs fails, summed along a path. -/
def riskOf : List ℕ → List ℚ → ℝ
  | g :: gs, δ :: ks => (1 - (δ : ℝ)) ^ triesOf g + riskOf gs ks
  | _, _ => 0

theorem riskOf_nonneg : ∀ (gs : List ℕ) (ks : List ℚ), (∀ δ ∈ ks, δ ≤ 1) → 0 ≤ riskOf gs ks
  | g :: gs, δ :: ks, h => by
    have h1 : (0 : ℝ) ≤ 1 - (δ : ℝ) := by have := h δ (.head _); rw [sub_nonneg]; exact_mod_cast this
    exact add_nonneg (pow_nonneg h1 _) (riskOf_nonneg gs ks fun x hx => h x (.tail _ hx))
  | [], _, _ => le_rfl
  | _ :: _, [], _ => le_rfl

theorem riskOf_append : ∀ (a b : List ℕ) (ks : List ℚ),
    riskOf (a ++ b) ks = riskOf a (ks.take a.length) + riskOf b (ks.drop a.length)
  | [], b, ks => by simp [riskOf]
  | _ :: _, b, [] => by cases b <;> simp [riskOf]
  | g :: a, b, δ :: ks => by
    rw [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons, riskOf, riskOf, riskOf_append, add_assoc]

theorem draw_risk {C : Type} {gv : ℕ} {d : Decode C} {δ : ℚ} {good : C → Prop} {k : C → Acc → VPlan O} {ε : ℝ}
    (hd : d.w ≤ 102) {μ : PMF C} (hμ : (PMF.uniformOfFintype (Fin d.w → Word)).map d.run = μ) (h0 : 0 ≤ δ)
    (h : ENNReal.ofReal δ ≤ Pr μ {c | good c}) (hε : 0 ≤ ε) (hk : ∀ c acc, good c → (k c acc).Risk ε) :
    (drawPlan key acc gv d δ good k).Risk ((1 - (δ : ℝ)) ^ triesOf gv + ε) := by
  rw [drawPlan, dif_pos hd]
  refine ⟨by exact_mod_cast h0, ?_, ε, hε, le_rfl, fun i _ v hv => hk _ _ hv⟩
  rw [chance_sample]
  have e : Pr (PMF.uniformOfFintype Val) {v | good (d.pad 102 hd fun j => v (Fin.natAdd 8 j))} = Pr μ {c | good c} := by
    rw [← hμ, ← map_stream d hd]
    simp only [Pr, PMF.toOuterMeasure_map_apply]
    rfl
  have le1 : Pr μ {c | good c} ≤ 1 := by
    rw [Pr, PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans (le_of_eq μ.tsum_coe)
  rw [e]
  exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top le1)).1 h

/-- **The prover's risk** along a tree of rounds. -/
theorem walk_risk {A : Type} {R : A → Prop} {k : A → Acc → VPlan O} {ε : ℝ} (hε : 0 ≤ ε)
    (hk : ∀ a acc, R a → (k a acc).Risk ε) :
    ∀ {p : Prot A} {ss : List Step} {gs : List ℕ} {ks : List ℚ} {acc : Acc}, Follows p ss → AllFit 1280 102 ss →
      gs.length = rounds ss → (∀ δ ∈ ks, 0 ≤ δ ∧ δ ≤ 1) → SurvBy R ks p →
      (walkPlan key R k p ss gs ks acc).Risk (riskOf gs ks + ε)
  | .done none, _, _, _, _, _, _, _, _, h => h.elim
  | .done (some a), ss, gs, ks, acc, _, _, _, _, h => by
    obtain ⟨rfl, h⟩ := h
    have : riskOf gs [] = 0 := by cases gs <;> rfl
    rw [this, zero_add]
    exact hk a acc h
  | .send M q, ss, gs, ks, acc, hf, hfit, hl, hks, h => by
    obtain ⟨d, ss, rfl, hs, hf⟩ := follows_send_inv hf
    rw [walkPlan, dif_pos ⟨rfl, h⟩]
    exact walk_risk hε hk (hf _) (allFit_cons.1 hfit).2 hl hks h.choose_spec
  | .chal C μ q, ss, gs, ks, acc, hf, hfit, hl, hks, h => by
    obtain ⟨d, ss, rfl, hμ, hf⟩ := follows_chal_inv hf
    rcases ks with _ | ⟨δ, ks⟩
    · exact h.elim
    rcases gs with _ | ⟨gv, gs⟩
    · cases hl
    rw [walkPlan, dif_pos rfl, riskOf, add_assoc]
    exact draw_risk (allFit_cons.1 hfit).1 hμ (hks δ (.head _)).1 h
      (add_nonneg (riskOf_nonneg gs ks fun x hx => (hks x (.tail _ hx)).2) hε) fun c _ hc =>
      walk_risk hε hk (hf _) (allFit_cons.1 hfit).2 (Nat.succ.inj hl) (fun x hx => hks x (.tail _ hx)) hc

/-! ## Fresh cells, and the count of calls -/

/-- The number of the open round. -/
def numOf (l : Link) : ℕ := l.next.num.val
/-- Under the key, the cells asked so far are those of rounds below `n` and of the first `τ` trees. -/
def Clear (key : Fin 8 → Word) (used : Set KCell) (n τ : ℕ) : Prop := ∀ c, (some key, c) ∈ used → match c with
  | .round _ i _ _ => i.val < n
  | .leaf t _ _ => ∃ j < τ, t = treeOf j
  | .node p _ _ => ∃ j < τ, p.tree = treeOf j
  | .keys _ => True
/-- With room for `R` more rounds and `B` more words of messages, the plan asks fresh cells, `c` at most. -/
def Tidy (key : Fin 8 → Word) (p : VPlan O) (l : Link) (τ R B c : ℕ) : Prop :=
  numOf l + R < 2 ^ 16 → l.msg.length + B < Nw → (∀ used, Clear key used (numOf l) τ → p.Fresh used) ∧ p.Cost c
/-- The words of the messages among the steps, and the tries of the nonces. -/
def msgWords : List Step → ℕ
  | [] => 0
  | .msg d :: ss => d.w + msgWords ss
  | .draw _ :: ss => msgWords ss
@[inherit_doc msgWords]
def triesAll (gs : List ℕ) : ℕ := (gs.map triesOf).sum

theorem msgWords_append : ∀ a b : List Step, msgWords (a ++ b) = msgWords a + msgWords b
  | [], b => (Nat.zero_add _).symm
  | .msg d :: a, b => by rw [List.cons_append, msgWords, msgWords, msgWords_append a b, Nat.add_assoc]
  | .draw _ :: a, b => msgWords_append a b

theorem cost_mono {C V O : Type} : ∀ {p : Plan C V O} {m m' : ℕ}, p.Cost m → m ≤ m' → p.Cost m'
  | .done _, _, _, _, _ => trivial
  | .ask _ _, _, _, h, e => ⟨h.1.trans e, fun v => cost_mono (h.2 v) (by omega)⟩
  | .seek .., _, _, ⟨m, h, k⟩, e => ⟨m, h.trans e, k⟩

variable {τ R B c : ℕ}
theorem Tidy.mono {p : VPlan O} {l : Link} {R' B' c' : ℕ} (h : Tidy key p l τ R B c) (hR : R ≤ R') (hB : B ≤ B')
    (hc : c ≤ c') : Tidy key p l τ R' B' c' := fun a b =>
  ⟨(h (by omega) (by omega)).1, cost_mono (h (by omega) (by omega)).2 hc⟩

theorem tidy_done {o : Option O} {l : Link} : Tidy key (.done o) l τ R B c := fun _ _ => ⟨fun _ _ => trivial, trivial⟩

theorem last_withNonce (l : Link) (gv i : ℕ) : ∃ cls cv, (withNonce l gv i).next.last =
    .round cls l.next.num cv (cut (l.msg ++ nonceWord gv i)) := by
  obtain ⟨c, _ | ch, v, r, m⟩ := l
  · exact ⟨c, 0, rfl⟩
  · exact ⟨ch.cls, cv v, rfl⟩

theorem numOf_closed (l : Link) (gv i : ℕ) (u : Val) (r : ℕ) (h : numOf l + 1 < 2 ^ 16) :
    numOf ((withNonce l gv i).closed u r) = numOf l + 1 := by
  obtain ⟨c, _ | ch, v, r', m⟩ := l
  · show ((0 : RoundNumber) + 1).val = 0 + 1
    rfl
  · show ((ch.num + 1 : RoundNumber) + 1).val = (ch.num + 1 : RoundNumber).val + 1
    have h' : (ch.num + 1 : RoundNumber).val + 1 < 2 ^ 16 := h
    exact Fin.val_add_one_of_lt (Fin.lt_iff_val_lt_val.2 (by rw [Fin.val_last]; omega))

theorem numOf_msg (l : Link) (m : List Word) : numOf { l with msg := m } = numOf l := by
  obtain ⟨c, _ | ch, v, r, m'⟩ := l <;> rfl

theorem cut_inj {a b : List Word} (ha : a.length ≤ Nw) (hb : b.length ≤ Nw) (h : cut a = cut b) : a = b := by
  have := congrArg Subtype.val h
  simp only [cut] at this
  rwa [List.take_of_length_le ha, List.take_of_length_le hb] at this

theorem Tidy.sent {p : VPlan O} {M : Type} {d : Decode M} {m : M} (h : Tidy key p (acc.sent (wordsFor d m)).link τ R B c) :
    Tidy key p acc.link τ R (d.w + B) c := fun a b => by
  have e : numOf (acc.sent (wordsFor d m)).link = numOf acc.link := numOf_msg _ _
  have := h (e ▸ a) (by simp only [Acc.sent, List.length_append, length_wordsFor]; omega)
  rwa [e] at this

theorem draw_tidy {C : Type} {gv : ℕ} {d : Decode C} {δ : ℚ} {good : C → Prop} {k : C → Acc → VPlan O} (wv : width gv ≤ 64)
    (hk : ∀ x acc, Tidy key (k x acc) acc.link τ R B c) :
    Tidy key (drawPlan key acc gv d δ good k) acc.link τ (R + 1) B (triesOf gv + c) := by
  by_cases hd : d.w ≤ 102
  swap
  · rw [drawPlan, dif_neg hd]; exact tidy_done
  rw [drawPlan, dif_pos hd]
  intro hR hB
  have e (i u) : numOf (acc.drawn gv i u (8 + d.w)).link = numOf acc.link + 1 := numOf_closed _ _ _ _ _ (by omega)
  have hk' (x i u) := hk x (acc.drawn gv i u (8 + d.w)) (by rw [e]; omega) (by simp only [Acc.drawn, Link.closed, List.length_nil]; omega)
  refine ⟨fun used hu => ⟨fun i _ hc => ?_, fun i hi j hj e => ?_, fun i hi v => (hk' _ i v).1 _ ?_⟩,
    c, le_rfl, fun i _ v => (hk' _ i v).2⟩
  · obtain ⟨cls, cv, e⟩ := last_withNonce acc.link gv i
    simp only [e] at hc
    exact lt_irrefl _ (hu _ hc)
  · obtain ⟨c1, v1, e1⟩ := last_withNonce acc.link gv i
    obtain ⟨c2, v2, e2⟩ := last_withNonce acc.link gv j
    simp only [e1, e2, keyCell] at e
    injection e with _ e
    injection e with _ _ _ e
    have ln : ∀ x, (acc.link.msg ++ nonceWord gv x).length ≤ Nw := fun x => by
      unfold nonceWord; split_ifs <;> simp <;> omega
    have e := List.append_cancel_left (cut_inj (ln i) (ln j) e)
    by_cases g0 : gv = 0
    · have : triesOf gv = 1 := by simp [triesOf, g0, width]
      simp only [Set.mem_Iio, this] at hi hj
      omega
    · simp only [nonceWord, g0, if_false, List.cons.injEq, and_true] at e
      have hi' : i < 2 ^ 64 := lt_of_lt_of_le hi (Nat.pow_le_pow_right two_pos wv)
      have hj' : j < 2 ^ 64 := lt_of_lt_of_le hj (Nat.pow_le_pow_right two_pos wv)
      have := congrArg Fin.val e
      simp only [Fin.val_ofNat] at this
      rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
  · rw [e]
    rintro c (hc | ⟨x, -, hx⟩)
    · have := hu c hc
      cases c <;> first | exact this | exact Nat.lt_succ_of_lt this
    · obtain ⟨cls, cv, e'⟩ := last_withNonce acc.link gv x
      simp only [e', keyCell] at hx
      injection hx with _ hx
      subst hx
      exact Nat.lt_succ_self _

/-- **The prover's cells are fresh and counted** along a tree of rounds. -/
theorem walk_tidy {A : Type} {Q : A → Prop} {k : A → Acc → VPlan O} (hk : ∀ a acc, Tidy key (k a acc) acc.link τ R B c) :
    ∀ {p : Prot A} {ss : List Step} {gs : List ℕ} {ks : List ℚ} {acc : Acc}, Follows p ss → (∀ g ∈ gs, width g ≤ 64) →
      Tidy key (walkPlan key Q k p ss gs ks acc) acc.link τ (rounds ss + R) (msgWords ss + B) (triesAll gs + c)
  | .done none, _, _, _, _, _, _ => tidy_done
  | .done (some a), _, _, _, acc, _, _ => (hk a acc).mono (by omega) (by omega) (by omega)
  | .send M' q, ss, gs, ks, acc, hf, hw => by
    obtain ⟨d, ss, rfl, hs, hf⟩ := follows_send_inv hf
    by_cases h : ∃ m, SurvBy Q ks (q m)
    · rw [walkPlan, dif_pos ⟨rfl, h⟩]
      exact (walk_tidy hk (hf _) hw).sent.mono le_rfl (by rw [msgWords]; omega) le_rfl
    · rw [walkPlan, dif_neg (fun h' => h h'.2)]
      exact tidy_done
  | .chal C μ q, ss, gs, ks, acc, hf, hw => by
    obtain ⟨d, ss, rfl, -, hf⟩ := follows_chal_inv hf
    rcases gs with _ | ⟨gv, gs⟩
    · exact tidy_done
    rcases ks with _ | ⟨δ, ks⟩
    · exact tidy_done
    rw [walkPlan, dif_pos rfl]
    exact (draw_tidy (hw gv (.head _)) fun x acc => walk_tidy hk (hf _) fun g hg => hw g (.tail _ hg)).mono
      (by rw [rounds]; omega) le_rfl (by simp only [triesAll, List.map_cons, List.sum_cons]; omega)

end Aggregate.Hashed.OnVr
