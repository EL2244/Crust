import Consensus.Proof.Wide.Global
import Consensus.Statement.Wide
/-! Runs of the wider game: what a vote and a certification show. -/
namespace Consensus.Wide
open Common Finset Classical _root_.Consensus.Frame

theorem calls_suffix {e W : WLog} (h : e <:+ W) : e.calls <:+ W.calls := by
  obtain ⟨l, rfl⟩ := h
  simp only [WLog.calls, List.filterMap_append]
  exact List.suffix_append _ _
theorem lift {W : WLog} {c r t} (h : (c, r) :: t <:+ W.calls) : ∃ e : WLog, (.base c, r) :: e <:+ W ∧ e.calls = t := by
  induction W with
  | nil => simp [WLog.calls] at h
  | cons a W ih =>
    have more : (c, r) :: t <:+ WLog.calls W → ∃ e : WLog, (.base c, r) :: e <:+ a :: W ∧ e.calls = t := fun h =>
      let ⟨e, h1, h2⟩ := ih h; ⟨e, h1.trans (List.suffix_cons _ _), h2⟩
    obtain ⟨a, r'⟩ := a
    cases a with
    | base c' =>
      rcases List.suffix_cons_iff.1 (show (c, r) :: t <:+ (c', r') :: WLog.calls W from h) with e | e
      · cases e; exact ⟨W, List.suffix_rfl, rfl⟩
      · exact more e
    | certify => exact more h
    | read => exact more h
theorem lift₀ {W : WLog} {s : Log} (h : s <:+ W.calls) : ∃ e : WLog, e <:+ W ∧ e.calls = s := by
  cases s with
  | nil => exact ⟨[], List.nil_suffix, rfl⟩
  | cons a t =>
    obtain ⟨e, h1, h2⟩ := lift (c := a.1) (r := a.2) h
    exact ⟨_, h1, by rw [← h2]; rfl⟩
theorem tail_suffix {α : Type} {a : α} {e W : List α} (h : a :: e <:+ W) : e <:+ W := (List.suffix_cons _ _).trans h
theorem mem_suffix {α : Type} {a : α} {W : List α} (h : a ∈ W) : ∃ e, a :: e <:+ W := by
  obtain ⟨l, e, rfl⟩ := List.mem_iff_append.1 h
  exact ⟨e, List.suffix_append _ _⟩
theorem did_base {e : WLog} {c r} (h : (WCall.base c, r) ∈ e) : Did e.calls c :=
  ⟨r, List.mem_filterMap.2 ⟨_, h, rfl⟩⟩

variable (M : Mode) (G : Setting) (W : WLog)
/-- The inputs that honest parties hash. -/
def inputs : List (Bytes × Bytes) := W.flatMap (·.1.inputs M)
/-- A run in which each call passed its rule, with no forgery and no collision. -/
structure Run : Prop where
  fits : M.Fits
  len : 2 ≤ G.length
  sound : ∀ c r e, (c, r) :: e <:+ W → Allowed M G e c
  clean : ∀ c r e, (c, r) :: e <:+ W → ∀ k ∈ c.shows G, CleanAt G W.calls (WLog.calls e) k
  apart : ∀ x ∈ inputs M W, ∀ y ∈ inputs M W, G.hash x.1 x.2 = G.hash y.1 y.2 → x = y

variable {M G W}
theorem mem_inputs {x} (h : x ∈ hashed W.calls) : x ∈ inputs M W := by
  obtain ⟨⟨c, r⟩, hc, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨⟨a, r'⟩, ha, e⟩ := List.mem_filterMap.1 hc
  cases a <;> cases e
  exact List.mem_flatMap.2 ⟨_, ha, hx⟩

theorem sound₀ (hs : ∀ c r e, (c, r) :: e <:+ W → Allowed M G e c) : Sound₀ G W.calls := fun c r t h => by
  obtain ⟨e, he, rfl⟩ := lift h
  have := hs _ _ _ he
  cases c with
  | vote i T j s g => exact ⟨this.1, this.2.1, this.2.2.1, by rintro k d rfl; exact this.2.2.2.2⟩
  | _ => exact this

namespace Run
variable (R : Run M G W)
include R
theorem sound₀ : Sound₀ G W.calls := Wide.sound₀ R.sound
theorem clean₀ : Clean G W.calls := fun c r t h pk m sig hk => by
  obtain ⟨e, he, rfl⟩ := lift h
  exact R.clean _ _ _ he _ hk pk m sig rfl
theorem apart₀ : Apart G W.calls := fun x hx y hy => R.apart x (mem_inputs hx) y (mem_inputs hy)
theorem header_eq {x y : Header} (hx : hd x ∈ inputs M W) (hy : hd y ∈ inputs M W)
    (e : (digest (S G) x).1 = (digest (S G) y).1) : x = y :=
  Header.input_inj (congrArg Prod.snd (R.apart _ hx _ hy (Subtype.ext e)))
/-- A block embeds one context. -/
theorem embeds_eq {x : Header} {c c' : Proposal} (h : Embeds W x c) (h' : Embeds W x c') : c = c' := by
  obtain ⟨rest, r, h⟩ := h
  obtain ⟨rest', r', h'⟩ := h'
  obtain ⟨e, he⟩ := mem_suffix h
  obtain ⟨e', he'⟩ := mem_suffix h'
  exact R.fits _ _ _ _ (R.apart _ (List.mem_flatMap.2 ⟨_, h, List.mem_cons_self⟩) _
    (List.mem_flatMap.2 ⟨_, h', List.mem_cons_self⟩) ((R.sound _ _ _ he).symm.trans (R.sound _ _ _ he')))
end Run

theorem Certified.mono {e e' : WLog} (h : e <:+ e') {T i j p} : Certified e T i j p → Certified e' T i j p :=
  fun ⟨g, r, hx⟩ => ⟨g, r, h.subset hx⟩
theorem Embeds.mono {e e' : WLog} (h : e <:+ e') {x c} : Embeds e x c → Embeds e' x c :=
  fun ⟨g, r, hx⟩ => ⟨g, r, h.subset hx⟩

variable (M G W) in
/-- A state s of the run in which the term T has few faulty members. -/
structure Snap (s : Log) (T : Term) : Prop extends Run M G W where
  hs : s <:+ W.calls
  few : Few s T
  term : InT G W.calls T
variable (W) in
/-- A time of the run no later than the state s. -/
def At (s : Log) (e : WLog) : Prop := e <:+ W ∧ e.calls <:+ s
theorem At.early {s : Log} {e e' : WLog} (h : At W s e) (h' : e' <:+ e) : At W s e' :=
  ⟨h'.trans h.1, (calls_suffix h').trans h.2⟩

variable (W) in
/-- Each list at hand was carried at the time e. -/
def Backed (s : Log) (T : Term) (e : WLog) (g : Grounds) : Prop := ∀ x, Seen g x → Carried W.calls s T e.calls x
variable (M G W) in
/-- Key i cast a vote at the time e', before e. -/
structure VoteAt (s : Log) (T : Term) (e e' : WLog) (i j : ℕ) (sub : Subject) (g : Grounds) : Prop where
  call : ∃ r, (.base (.vote i T j sub g), r) :: e' <:+ e
  backed : Backed W s T e' g
  rule : Rule M G e' T i j g sub
  block : Hashed W.calls g.block
  parent : Hashed W.calls g.parent
variable (W) in
/-- A validator whose key has not leaked by s certified p before e. -/
def Sure (s : Log) (T : Term) (e : WLog) (p : Proposal) : Prop :=
  ∃ i j, ¬ Did s (.corrupt i) ∧ Certified e T i j p

variable {s : Log} {T : Term} {e e' : WLog} {i j : ℕ} {g : Grounds} {p : Proposal} {sub : Subject}
theorem VoteAt.early (h : VoteAt M G W s T e e' i j sub g) : e' <:+ e := let ⟨_, h⟩ := h.call; tail_suffix h
theorem Sure.mono (h : e <:+ e') : Sure s T e p → Sure s T e' p := fun ⟨i, j, a, b⟩ => ⟨i, j, a, b.mono h⟩

namespace Snap
variable (R : Snap M G W s T)
include R

theorem backed {c r} (he : At W s ((c, r) :: e))
    (hl : ∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length)
    (hc : c.shows G = (Call.vote 0 T 0 (.nullify 0 0) g).shows G) : Backed W s T e g := by
  intro x hx
  obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hx
  obtain ⟨A, a, b, d⟩ := Frame.cast_set R.sound₀ R.apart₀ R.hs (he.early (List.suffix_cons _ _)).2 R.term (hl l hl').1
    fun x hx => R.clean _ _ _ he.1 _ (hc ▸ shows_vote hl' hx)
  exact ⟨A, a ▸ (hl l hl').2, b, d⟩

theorem vote_at (he : At W s e) (hv : Did e.calls (.vote i T j sub g)) : ∃ e', VoteAt M G W s T e e' i j sub g := by
  obtain ⟨r, t, ht⟩ := did_iff.1 hv
  obtain ⟨e', he', rfl⟩ := lift ht
  obtain ⟨-, -, -, hl, hr⟩ := R.sound _ _ _ (he'.trans he.1)
  have hm := (ht.trans (calls_suffix he.1)).subset List.mem_cons_self
  exact ⟨e', ⟨r, he'⟩, R.backed (he.early he') hl rfl, hr, mem_hashed hm (by simp [Call.inputs]),
    mem_hashed hm (by simp [Call.inputs])⟩

theorem cert_at (he : At W s e) (hc : Certified e T i j p) : ∃ g e', e' <:+ e ∧ Holds W.calls T j i ∧
    Backed W s T e' g ∧ CertRule M G e' T i j g p ∧ hd g.block ∈ inputs M W ∧ hd g.parent ∈ inputs M W := by
  obtain ⟨g, r, hx⟩ := hc
  obtain ⟨e', he'⟩ := mem_suffix hx
  obtain ⟨-, hh, hl, hr⟩ := R.sound _ _ _ (he'.trans he.1)
  have hm := he.1.subset hx
  exact ⟨g, e', tail_suffix he', hh.mono (calls_suffix ((tail_suffix he').trans he.1)), R.backed (he.early he') hl rfl,
    hr, List.mem_flatMap.2 ⟨_, hm, by simp [WCall.inputs]⟩, List.mem_flatMap.2 ⟨_, hm, by simp [WCall.inputs]⟩⟩

theorem notarized_of_cert (he : At W s e) (hc : Certified e T i j p) : Carried W.calls s T e.calls (.notarize p) :=
  let ⟨_, _, h1, _, h2, h3, _⟩ := R.cert_at he hc
  (h2 _ h3.1).mono (calls_suffix h1)

theorem sure_of_finalized (he : At W s e) (hf : Carried W.calls s T e.calls (.finalize p)) : Sure s T e p := by
  obtain ⟨j, i, g, hg, hv⟩ := one_good R.few R.term.1.2.2.1 p.epoch hf R.hs
  obtain ⟨e', hv⟩ := R.vote_at he hv
  exact ⟨i, j, hg.2.1, hv.rule.1.mono hv.early⟩

theorem notarized_of_firm (he : At W s e) (hb : Backed W s T e g) (hf : Firm e T i j g p) :
    Carried W.calls s T e.calls (.notarize p) :=
  hf.elim (R.notarized_of_cert he) fun h =>
    let ⟨_, _, _, h⟩ := R.sure_of_finalized he (hb _ h); R.notarized_of_cert he h

theorem sure_of_firm (he : At W s e) (hb : Backed W s T e g) (hi : ¬ Did s (.corrupt i)) (hf : Firm e T i j g p) :
    Sure s T e p :=
  hf.elim (fun h => ⟨i, j, hi, h⟩) fun h => R.sure_of_finalized he (hb _ h)

/-- A proposal that a validator knows has a notarize vote that passed its rule. -/
theorem voted_of_known (he : At W s e) (hb : Backed W s T e g) (hk : Firm e T i j g p ∨ Hoped e T i j g p) :
    ∃ i j g, Did e.calls (.vote i T j (.notarize p) g) := by
  have one : Carried W.calls s T e.calls (.notarize p) → ∃ i j g, Did e.calls (.vote i T j (.notarize p) g) := fun h =>
    let ⟨j, i, g, _, hv⟩ := one_good R.few R.term.1.2.2.1 p.epoch h R.hs; ⟨i, j, g, hv⟩
  rcases hk with h | ⟨g', h⟩ | h
  · exact one (R.notarized_of_firm he hb h)
  · exact ⟨i, j, g', h⟩
  · exact one (hb _ h)

end Snap
end Consensus.Wide
