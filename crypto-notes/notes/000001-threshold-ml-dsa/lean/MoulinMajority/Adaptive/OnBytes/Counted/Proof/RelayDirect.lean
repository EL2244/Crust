import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRep
import Common.LowBits.Proof.Prog
/-! # The steps of the first relay, read with no draw -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {z : Seen G}

/-! ## The PRF and G under secrets, on encoded inputs -/
def Seen.prf (z : Seen G) (kind : Fin 4) (e : ℕ ⊕ Bytes) (w y : Bytes) : OnCells Stream :=
  e.elim (fun c => rawAt z.m (kind, c, w, y)) fun b => Stored.ask z.s z.m (.prf b w y)
def Seen.kem (z : Seen G) (e : ℕ ⊕ Bytes) (y : Bytes) : OnCells Stream :=
  z.prf 0 (e.elim (fun c => if c ∈ z.s.shownKems then .inr (z.s.secret c) else .inl c) .inr) (label "pair") y
def Seen.g (z : Seen G) (e : ℕ ⊕ Bytes) (w y : Bytes) : OnCells Stream :=
  e.elim (fun c => Stored.own z.s z.m (2, c, w, y)) fun b => Stored.ask z.s z.m (.g w (encode [b] ++ y))

/-! ## Passing a host through the forms of programs -/
section
variable {Q Q' ι γ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))
export Common.LowBits (via_bind via_map via_pure via_sample via_call via_each)
theorem via_fresh (n : ℕ) : (fresh n : Prog Q R Bytes).via g = fresh n := rfl
theorem via_ite (P : Prop) [Decidable P] (q q' : Prog Q R α) : (if P then q else q').via g = if P then q.via g else q'.via g := by split_ifs <;> rfl
theorem via_option (o : Option γ) (q : Prog Q R α) (f : γ → Prog Q R α) : (o.elim q f).via g = o.elim (q.via g) fun a => (f a).via g := by
  cases o <;> rfl
theorem via_sum (o : ι ⊕ γ) (f : ι → Prog Q R α) (f' : γ → Prog Q R α) :
    (o.elim f f').via g = o.elim (fun a => (f a).via g) fun a => (f' a).via g := by cases o <;> rfl
theorem via_fold {f : α → ι → Prog Q R α} {f' : α → ι → Prog Q' R' α} (h : ∀ a x, (f a x).via g = f' a x) :
    ∀ (l : List ι) a, (l.foldlM f a).via g = l.foldlM f' a
  | [], _ => rfl
  | x :: l, a => by rw [List.foldlM_cons, List.foldlM_cons, via_bind, h]; exact congrArg _ (funext (via_fold h l))
theorem via_name (s : HiddenStore G) (c : ℕ) : (s.name c : Prog Q R _).via g = s.name c := by unfold HiddenStore.name; split_ifs <;> rfl
theorem via_fall (s : HiddenStore G) (h set pads) : (s.fall h set pads : Prog Q R _).via g = s.fall h set pads := by
  simp only [HiddenStore.fall, via_bind, via_pure]
  congr 1
  · exact via_fold g (fun _ _ => by split_ifs <;> rfl) ..
  funext; congr 1
  · exact via_fold g (via_name g) ..
  funext; congr 1
  exact via_fold g (fun _ _ => rfl) ..
theorem leaves_via {P : α → Prop} : ∀ {q : Prog Q R α}, Leaves P q → Leaves P (q.via g)
  | .ret _, h => h | .draw _ _, h => fun b => leaves_via (h b)
  | .ask x _, h => Hop.leaves_bind (Hop.leaves_true (g x)) fun r _ => leaves_via (h r)
theorem Ex.leaves {J : Port Q R} {q : Prog Q R α} {r : Rep α} {P : α → Prop} (h : Cost.Ex E δ J v q r c m)
    (l : Leaves P q) : Cost.Ex E δ J v q (fun a w => r a w ∧ P a) c m := by
  have key {T : α → Val × ℕ → ℕ → Prop} {q y} (h : Sim δ J T q y) : Leaves P q → Sim δ J (fun a y g => T a y g ∧ P a) q y := by
    induction h with
    | ret h => exact fun l => .ret ⟨h, l⟩
    | ask hc _ ih => exact fun l => .ask hc fun r w g => ih r w g (l r)
    | draw C b hC _ ih => exact fun l => .draw C b hC fun y g => ih y g (l y.1)
    | alike h h' _ ih => exact fun l => .alike h h' (ih (h.2.leaves l))
  exact ⟨(key h.out l).mono fun _ _ _ e => ⟨⟨e.1.1, e.2⟩, e.1.2⟩⟩
end

/-! ## Steps -/
theorem sees.filled {u : Val} (h : sees z u) : Stored.Filled z.s z.m := h.2.2.2.2.2.filled
/-- The program draws no stream, so it leaves the memo as it is. -/
def Still (m : Memo) (q : Sh α) : Prop := q.serve Stored.cell m = (·, m) <$> q.via (read m)
section
variable {γ : Type} {m : Memo}
theorem Still.pure {a : α} : Still m (pure a) := rfl
theorem Still.bind {q : Sh α} {f : α → Sh γ} (h : Still m q) (h' : ∀ a, Still m (f a)) : Still m (q >>= f) := by
  unfold Still at *
  rw [LowBits.serve_bind, h, via_bind, bind_map_left, _root_.map_bind]
  exact congrArg _ (funext h')
theorem Still.map {q : Sh α} {f : α → γ} (h : Still m q) : Still m (f <$> q) := h.bind fun _ => .pure
theorem Still.sample {l : PMF α} : Still m (sample l) := rfl
theorem Still.each : ∀ {n : ℕ} {f : Fin n → Sh α}, (∀ i, Still m (f i)) → Still m (each n f)
  | 0, _, _ => .pure
  | _ + 1, _, h => (h 0).bind fun _ => (Still.each fun i => h i.succ).bind fun _ => .pure
theorem Still.pub {x : Fun} : Still m (call (Cell.pub x)) := by rw [Still, LowBits.serve_call, via_call]; rfl
theorem Still.raw {x : Place} : Still m (call (Cell.own x)) := by rw [Still, LowBits.serve_call, via_call]; rfl
end
section
variable (h : Stored.Filled z.s z.m)
include h
theorem own_both (x : Place) : Still z.m (z.s.own x) ∧ (z.s.own x).via (read z.m) = Stored.own z.s z.m x := by
  unfold HiddenStore.own Stored.own Stored.known
  rcases e : z.s.fixed.lookup x with _ | ⟨⟨n, v⟩ | ⟨y, r, d⟩ | ⟨c, v⟩ | b, j⟩
  · exact ⟨.raw, by dsimp only; rw [via_call, read, rawAt]; cases z.m.raw x <;> rfl⟩
  · obtain ⟨u, r⟩ := Option.ne_none_iff_exists'.1 (h _ (UniformRelay.Early.mem_of_lookup e))
    exact ⟨Still.raw.map, by dsimp only at r ⊢; rw [via_map, via_call, read, rawAt, r]; rfl⟩
  · obtain ⟨u, r⟩ := Option.ne_none_iff_exists'.1 (h _ (UniformRelay.Early.mem_of_lookup e))
    refine ⟨Still.map ?_, rfl⟩
    rw [Still, LowBits.serve_call, via_call, Stored.cell, Circuits.streams, read, r]; exacts [rfl, nofun, nofun]
  · obtain ⟨u, r⟩ := Option.ne_none_iff_exists'.1 (h _ (UniformRelay.Early.mem_of_lookup e))
    refine ⟨Still.map ?_, rfl⟩
    rw [Still, LowBits.serve_call, via_call, Stored.cell, Circuits.streams, read, r]; exacts [rfl, nofun, nofun]
  · exact ⟨Still.raw.map, by dsimp only; rw [via_map, via_call, read, rawAt]; cases z.m.raw x <;> rfl⟩
theorem via_own (x : Place) : (z.s.own x).via (read z.m) = Stored.own z.s z.m x := (own_both h x).2
theorem ask_both (x : Fun) : Still z.m (z.s.ask x) ∧ (z.s.ask x).via (read z.m) = Stored.ask z.s z.m x := by
  cases x with
  | hash y => exact ⟨.pub, rfl⟩
  | g w y =>
    dsimp only [HiddenStore.ask, Stored.ask, Stored.target]
    cases z.s.opened.find? _
    · cases z.s.disclosed.find? _
      exacts [⟨.pub, rfl⟩, own_both h _]
    · exact own_both h _
  | prf key w y =>
    dsimp only [HiddenStore.ask, Stored.ask, Stored.target]
    cases (if w = label "pair" then _ else _ : Option (Fin 4 × ℕ))
    exacts [⟨.pub, rfl⟩, own_both h _]
theorem via_ask (x : Fun) : (z.s.ask x).via (read z.m) = Stored.ask z.s z.m x := (ask_both h x).2
theorem via_prf (o e x y) : (z.s.prfAt o e x y).via (read z.m) = z.prf o e (label x) (encode y) := by
  cases e; exacts [via_call .., via_ask h (.prf ..)]
theorem via_kem (e y) : (z.s.kemAt e y).via (read z.m) = z.kem e (encode y) := by
  rcases e with c | b
  · simp only [HiddenStore.kemAt, Seen.kem, Sum.elim_inl]; split_ifs; exacts [via_ask h (.prf ..), via_call ..]
  · exact via_ask h (.prf ..)
theorem via_g (e x y) : (z.s.gAt e x y).via (read z.m) = z.g e (label x) (encode y) := by
  rcases e with c | b
  · exact via_own h _
  · refine (via_ask h (.g (label x) (encode (b :: y)))).trans ?_
    rw [show encode (b :: y) = encode [b] ++ encode y by simp [encode]]; rfl
theorem still_answer (k : Kit G) (x : SecretCall G) : Still z.m (z.s.answer k x) := by
  have own (x) := (own_both h x).1
  have ask (x) := (ask_both h x).1
  have prf (o e x y) : Still z.m (z.s.prfAt o e x y) := by cases e; exacts [.raw, ask (.prf ..)]
  have kem (e y) : Still z.m (z.s.kemAt e y) := by
    rcases e with c | b
    · simp only [HiddenStore.kemAt, Sum.elim_inl]; split_ifs; exacts [ask (.prf ..), .raw]
    · exact ask (.prf ..)
  have g (e x y) : Still z.m (z.s.gAt e x y) := by cases e; exacts [own _, ask (.g ..)]
  have draws (x b) : Still z.m (z.s.draws x b) := by
    unfold HiddenStore.draws; split
    · exact .pure
    · split_ifs; exacts [(own _).map, Still.sample.map]
  cases x with
  | hedge | source | seed | nonce => rfl
  | ask f => exact (ask f).map
  | hash => exact Still.pub.map
  | outside => exact (kem ..).map
  | tag => exact (prf ..).map
  | commitHash => exact (g ..).map
  | enc o =>
    rcases o with o | o
    · simp only [HiddenStore.answer]; cases z.s.owner <;> rfl
    · rfl
  | pair =>
    simp only [HiddenStore.answer]; refine Still.map ?_; split
    · exact (kem ..).bind fun _ => (kem ..).bind fun _ => .pure
    · split_ifs; exacts [.pure, (kem ..).map]
  | run =>
    simp only [HiddenStore.answer]; refine Still.map ?_; split
    · exact (prf ..).map
    · split_ifs; exacts [(own _).map, .pure]
  | check => simp only [HiddenStore.answer]; split_ifs; exacts [.pure, (prf ..).map]
  | onlinePad n =>
    simp only [HiddenStore.answer]; cases z.s.pairs.getD n (.inr [])
    exacts [draws .., (prf ..).map]
  | draws n x =>
    simp only [HiddenStore.answer]; cases x.input
    · exact .pure
    · cases z.s.names.getD n (.inr [])
      exacts [draws .., (g ..).map]
  | dither | wide => simp only [HiddenStore.answer]; split_ifs; exacts [Still.sample.map, (Still.each fun _ => g ..).map]
  | disclose =>
    simp only [HiddenStore.answer]; split
    · exact .pure
    · cases z.s.disclosed.lookup _ <;> rfl
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    · simp only [HiddenStore.answer]; cases x.input
      · exact .pure
      · refine Still.map ?_
        cases z.s.names.getD n (.inr [])
        exacts [prf 2 (.inl _) .., g (.inr _) ..]
    · exact (prf ..).map
  | fall o set pads =>
    have fold {ι : Type} {f : HiddenStore G → ι → Sh (HiddenStore G)} (u : ∀ s x, Still z.m (f s x)) (l : List ι) (s) : Still z.m (l.foldlM f s) := by
      induction l generalizing s with
      | nil => exact .pure
      | cons x l ih => rw [List.foldlM_cons]; exact (u s x).bind ih
    refine (fold (fun _ _ => ?_) ..).bind fun _ => (fold (fun _ _ => ?_) ..).bind fun _ => (fold (fun _ _ => ?_) ..).bind fun _ => .pure
    · split_ifs <;> rfl
    · unfold HiddenStore.name; split_ifs <;> rfl
    · rfl
theorem answer_eq (k : Kit G) (x : SecretCall G) (o : ¬ Linking.Sec.isOra x) : Stored.answer k x (z.s, z.m) = direct k x z >>= fun y =>
    (fun m' => (y.1, y.2, m')) <$> (y.2.fixed.drop z.s.fixed.length).foldlM Stored.keep z.m := by
  have e : Stored.answer k x (z.s, z.m) = ((Stored.trimmed z.s z.m).answer k x).serve Stored.cell z.m >>= fun y =>
      (fun m' => (y.1.1, y.1.2, m')) <$> (y.1.2.fixed.drop (Stored.trimmed z.s z.m).fixed.length).foldlM Stored.keep y.2 := by
    cases x <;> first | rfl | exact (o rfl).elim
  rw [e, Twin.trimmed_eq h, still_answer h k x, bind_map_left]
end
theorem light_fixed (k : Kit G) (x : SecretCall G) (e : heavy x = false) : Leaves (fun r => r.2.fixed = z.s.fixed) (direct k x z) := by
  refine leaves_via _ ?_
  have note {t : HiddenStore G} {n x} : (t.note n x).fixed = t.fixed := by unfold HiddenStore.note; split_ifs <;> rfl
  cases x <;> cases e
  case hedge | source => rfl
  case hash | outside | tag | commitHash => exact Hop.leaves_map _ fun _ => rfl
  case nonce => exact Hop.leaves_map _ fun _ => note
  case seed => exact note
  case enc o =>
    rcases o with o | o
    · simp only [HiddenStore.answer]
      cases z.s.owner
      · rfl
      · exact Hop.leaves_map _ fun _ => note.trans (by split_ifs <;> rfl)
    · exact Hop.leaves_map _ fun _ => note
  case pair =>
    simp only [HiddenStore.answer]; split
    · simp only [_root_.map_bind, map_pure]
      exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
    · split_ifs
      exacts [rfl, by rw [Functor.map_map]; exact Hop.leaves_map _ fun _ => rfl]
  case run =>
    simp only [HiddenStore.answer]; split
    · rw [Functor.map_map]; exact Hop.leaves_map _ fun _ => rfl
    · split_ifs
      exacts [by rw [Functor.map_map]; exact Hop.leaves_map _ fun _ => rfl, rfl]
  case check => simp only [HiddenStore.answer]; split_ifs; exacts [rfl, Hop.leaves_map _ fun _ => rfl]
end MoulinMajority.Adaptive.OnBytes.Code.Relay
