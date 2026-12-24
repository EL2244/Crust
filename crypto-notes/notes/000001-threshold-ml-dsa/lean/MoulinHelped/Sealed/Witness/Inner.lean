import MoulinHelped.Sealed.Witness.Rounds
import MoulinHelped.Proof.Packed.Base
/-! # Inner steps that pass, and online rounds -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out In Batch Phase hear send asked answered proceed share holding)
open MoulinHelped.Witness (servedW)
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {i : Party G}
  {th th' rid : Dig} {t : Task G} {r : Broadcast G} {handed : Bool → Party G → Vals} {x l : Party G → Vals} {E E' : Party G → Finset (Party G)}
  {b b' : Party G → Message G}

variable (o K) in
/-- The tags of party j on its message, if it is a sender of its echo. -/
def tagsAt (th : Dig) (E : Party G → Finset (Party G)) (b : Party G → Message G) (j : Party G) : Party G → Mac :=
  if j ∈ E j then fun k => echoAt o K j k th ((b j).entry k) else 0
section
variable {O Q : Type} {R : Q → Type}
/-- The run has sent the step s and waits with k. -/
def On (a : Run G O O Q R β) (s : Outgoing G O) (k : Broadcast G → (Party G → Vals) → PartySteps G O Q R β) : Prop := a.wait = some k ∧ a.log.head? = some (s, s.body a.own)
variable {a : Run G O O Q R β} {s : Outgoing G O} {k : Broadcast G → (Party G → Vals) → PartySteps G O Q R β}
theorem heard (hK : Keyed K st) (late) (hi : a.party = i) (h : On a s k) (e : l = if s.spread then handed false else r.list)
    (own : b i = s.body a.own) (own' : l i = (b i).entry i) (ok : ∀ j ∈ s.echo, j ∈ E j ∧ l j = (b j).entry i) :
    eval (needsAt o i (st i) rid th th') (hear t late a r handed fun j => tagsAt o K th E b j i) = some (.inr (k r l)) := by
  refine eval_hear _ _ _ _ h.1 h.2 l e (by rw [hi, own', own]) fun j m => ?_
  obtain ⟨u, v⟩ := ok j (mem_of_mem_erase m)
  exact (wants_check hK ..).trans (by simp only [tagsAt, if_pos u, v, decide_true])
theorem sent (hK : Keyed K st) (late) (hi : a.party = i) (hE : E i = s.echo) (hb : b i = s.body a.own) :
    eval (needsAt o i (st i) rid th th') (send t late a (.send s k)) =
      ((.sent (b i), tagsAt o K th' E b i), { a with wait := some k, log := (s, s.body a.own) :: a.log }) := by
  rw [eval_send, tagsAt, hE, hb, hi]
  refine congrArg (fun x => ((_, x), _)) ?_
  split_ifs
  exacts [funext fun j => wants_tag hK .., rfl]
end
abbrev ora (o : Tables G) : Oracles := fun z => o (.inl z)
variable {sh : Sessions.Shares G} {c : Sessions.Coins G} {m : Memory G} {level : List KeyInfo → ℕ → ℕ}
theorem eval_proceed (a : Phase G) (p) : eval (needsAt o i (st i) rid th th') (proceed t a p) =
    eval (needsAt o i (st i) rid th th') (send t true a (servedW (ora o) p).2) := by rw [proceed, eval_bind, eval_asked]; rfl
/-- A reply after the commit point. -/
theorem late_step (hK : Keyed K st) {a₀ κ} {a : Phase G} {s k} (hb : m.batch = some a₀) (hp : m.phases κ = some a) (hi : a.party = i) (h : On a s k)
    (hr : r.request.1 = []) (e : x = if s.spread then handed false else r.list) (own : b i = s.body a.own) (own' : x i = (b i).entry i)
    (ok : ∀ j ∈ s.echo, j ∈ E j ∧ x j = (b j).entry i) : let a' : Phase G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none }
    let y := eval (needsAt o i (st i) rid th th') (send a₀.transcript.task true a' (servedW (ora o) (k r x)).2)
    eval (needsAt o i (st i) rid th th') (Sessions.step (V := V) level i sh c m κ (.inr (.reply r handed fun j => tagsAt o K th E b j i))) =
      (y.1, { m with phases := update m.phases κ (some y.2) }) := by
  intro a' y
  have : Sessions.step (V := V) level i sh c m κ (.inr (.reply r handed fun j => tagsAt o K th E b j i)) =
      Sessions.replyAfter a₀.transcript.task m κ a r handed fun j => tagsAt o K th E b j i := by
    cases κ <;> simp only [Sessions.step, hb, hp, hr, ne_eq, not_true, if_false]
  rw [this, Sessions.replyAfter, eval_bind, heard hK true hi h e own own' ok]
  simp only [Sum.elim_inr, eval_bind, eval_proceed, eval_pure]; rfl
/-- A reply before the commit point. -/
theorem early_step (hK : Keyed K st) {a : Batch G} {s k} (hm : m = { batch := some a }) (hi : a.party = i) (h : On a s k)
    (hr : r.request.1 = []) (e : s.spread = false) (own : b i = s.body a.own) (own' : r.list i = (b i).entry i)
    (ok : ∀ j ∈ s.echo, j ∈ E j ∧ r.list j = (b j).entry i) {w : PartyState G} (hw : w = ⟨a.own.streams,
      a.transcript.task.receives a.transcript.past.length a.own.received handed,
      if a.transcript.past.length = 1 ∧ i ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then nth (c i) else a.own.dither⟩) :
    let a' : Batch G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, own := w, wait := none }
    let z := eval (needsAt o i (st i) rid th th') (Sessions.step (V := V) level i sh c m 0 (.inr (.reply r handed fun j => tagsAt o K th E b j i)))
    (∀ s' k', k r r.list = .send s' k' → let y := eval (needsAt o i (st i) rid th th') (send a.transcript.task false a' (.send s' k'))
      z = (y.1, { batch := some y.2 })) ∧
    ∀ κ, k r r.list = .done κ → z = eval (needsAt o i (st i) rid th th') (Sessions.commit i sh m a' κ) := by
  intro a' z
  have : Sessions.step (V := V) level i sh c m 0 (.inr (.reply r handed fun j => tagsAt o K th E b j i)) =
      Sessions.replyBefore i sh c m a r handed fun j => tagsAt o K th E b j i := by
    simp only [Sessions.step, hm, hr, ne_eq, not_true, if_false, if_true]
  have z' : z = eval (needsAt o i (st i) rid th th') (match k r r.list with
      | .done κ => Sessions.commit i sh m a' κ
      | p => (fun y => (y.1, { m with batch := some y.2 })) <$> send a.transcript.task false a' p) := by
    simp only [z, this, a', hw]
    rw [Sessions.replyBefore, eval_bind, heard hK false hi h (by rw [e]; rfl) own own' ok]; rfl
  exact ⟨fun s' k' u => by rw [z', u, hm]; exact eval_map .., fun κ u => by rw [z', u]⟩
theorem commit_step (hK : Keyed K st) {a : Batch G} {S key} {n : Size} (hn : n.slots = 0) {κ : PrepResult G} {s k} {w : OutputShares} (ht : a.transcript.task = .batch S key n)
    (hw : w = update (κ.out i a.own) .key (cut (2944, 1280) ((share sh (.batch S key n) i).getD 0)))
    (e : (some <$> openMaskedKey (.batch S key n) i key (a.transcript.reply 4).word κ.revealed : PostCommit G _) = .send s k)
    (hE : E i = s.echo) (hb : b i = s.body w) :
    eval (needsAt o i (st i) rid th th') (Sessions.commit i sh m a κ) = ((.sent (b i), tagsAt o K th' E b i),
      ⟨some a, update m.phases 0 (some ⟨i, a.transcript, w, [(s, s.body w)], some k, none⟩)⟩) := by
  obtain ⟨_, ⟨_, past⟩, _, _, _, _⟩ := a
  obtain rfl := ht
  have : (⟨.batch S key n, past⟩ : Transcript G).afterCommit = ⟨.batch S key n, past⟩ := if_pos hn
  simp only [Sessions.commit, this, eval_bind, eval_proceed, eval_pure]
  rw [e, ← hw, show (servedW (ora o) (.send s k)).2 = .send s k from rfl, sent (i := i) hK true (by rfl) hE (by exact hb)]
end MoulinHelped.Sealed.Seen
