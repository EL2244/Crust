-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat.Proof.Agrees
import Refine.FlatRegistered.Proof.Same.Keyed
import Refine.FlatRegistered.Proof.Own.Limbs
import Refine.FlatRegistered.Proof.Same.Fq
import Refine.FlatRegistered.Proof.Same.Fp
import Rust.FlatVerifyRegistered.Funs.Link
import Rust.FlatVerifyRegistered.Funs.Primes
/-! # The reader of the proof -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Flat3 (Frame Srt Val)
open Aggregate.Reader (Nw)
open Refine.Flat203 (RoundsBy TreeBy eight keyBytes)

abbrev Reader : Type := transcript.whole.Reader
abbrev Map : Type := transcript.whole.Map
variable [X : Ext]

section
variable [F : Frame] {g : Cell Srt → Val} {κ : Fin 8 → Word} {a k : ℕ} {tr : Reader} {s : Refine.Flat203.St}
/-- The reader stands for s. The words that are left, and a more, cannot pass the bound on messages. -/
structure Stands (κ : Fin 8 → Word) (a k : ℕ) (tr : Reader) (s : Refine.Flat203.St) : Prop where
  chain : Chained κ tr.chain s.link s.read
  rest : wds tr.rest.val = s.rest
  msg : s.link.msg.length + s.rest.length + a ≤ Nw
  left : (s.fresh ∧ k ≤ 208) ∨ (¬ s.fresh ∧ s.read + k ≤ 216)

theorem Stands.mono {a' k' : ℕ} (h : Stands κ a k tr s) (ha : a' ≤ a) (hk : k' ≤ k) : Stands κ a' k' tr s := by
  obtain ⟨h1, h2, h4, h5⟩ := h
  exact ⟨h1, h2, by omega, h5.imp (fun x => ⟨x.1, by omega⟩) fun x => ⟨x.1, by omega⟩⟩

theorem Stands.hints (h : Stands κ a k tr s) (n : Usize) : tr.hints n ⦃ r tr' =>
    if n.val ≤ s.rest.length then ∃ w, r = .Ok w ∧ wds w.val = s.rest.take n.val ∧ w.length = n.val ∧
      Stands κ (a + n.val) k tr' { s with rest := s.rest.drop n.val } else ∃ e, r = .Err e ⦄ := by
  have hl : tr.rest.length = s.rest.length := by rw [← h.rest, wds_length]
  unfold transcript.whole.Reader.hints
  refine WP.spec_bind (core.slice.Slice.split_at_checked_spec tr.rest n) fun o ho => ?_
  rcases o with _ | ⟨w, rest⟩
  · simp only [core.option.Option.ok_or, branch_err, residual_err, bind_tc_ok, WP.spec_ok, WP.uncurry']
    have ho' : tr.rest.length < n.val := ho
    rw [if_neg (by omega)]
    exact ⟨_, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := ho
    have c : n.val ≤ s.rest.length := hl ▸ h1
    simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    simp only [WP.uncurry']
    rw [if_pos c]
    have := h.msg
    exact ⟨w, rfl, by rw [h2, ← h.rest]; exact List.map_take, by simp [h2]; exact h1, h.chain,
      by rw [h3, ← h.rest]; exact List.map_drop,
      by simp only [List.length_drop]; omega, h.left⟩

theorem Stands.absorb (w : Slice U64) (h : Stands κ (a + w.length) k tr s) (hw : 1 ≤ w.length) :
    tr.absorb w ⦃ tr' => Stands κ a 208 tr' { s with link.msg := s.link.msg ++ wds w.val } ⦄ := by
  have h2 := h.msg
  unfold transcript.whole.Reader.absorb
  step with absorb_words_spec h.chain w (by omega) as ⟨c, hc⟩
  have hf : Refine.Flat203.St.fresh { s with link.msg := s.link.msg ++ wds w.val } := .inl fun e => by
    have := congrArg List.length e
    rw [List.length_append, wds_length, List.length_nil] at this
    simp only [Slice.length] at hw
    omega
  exact ⟨hc, h.rest, by simp only [List.length_append, wds_length]; simp only [Slice.length] at h2; omega, .inl ⟨hf, le_rfl⟩⟩

theorem Stands.draw (hg : RoundsBy X.sha512 roundLabel κ g) (h : Stands κ a (k + 1) tr s) : tr.draw ⦃ x tr' =>
    ∃ s', Refine.Flat203.word g s = some (wd x, s', False) ∧ Stands κ a k tr' s' ⦄ := by
  have h2 := h.msg
  unfold transcript.whole.Reader.draw Refine.Flat203.word
  rcases h.left with ⟨f, hk⟩ | ⟨f, hk⟩
  · rw [if_pos f]
    step with squeeze_fresh hg h.chain (h.chain.2.2.2.1.2 f) (by omega) as ⟨x, c, e1, e2⟩
    have nf : ¬ Refine.Flat203.St.fresh { s with link := s.link.closed (g s.link.next.last), read := 9 } := by
      simp [Refine.Flat203.St.fresh, Aggregate.Flat3.Link.closed]
    exact ⟨{ s with link := s.link.closed (g s.link.next.last), read := 9 }, by rw [e1], e2, h.rest,
      by show 0 + s.rest.length + a ≤ Nw; omega, .inr ⟨nf, by show 9 + k ≤ 216; omega⟩⟩
  · rw [if_neg f, if_pos (by omega)]
    step with squeeze_open h.chain (by simpa using fun e => f (h.chain.2.2.2.1.1 e)) (by omega) as ⟨x, c, e1, e2⟩
    have nf : ¬ Refine.Flat203.St.fresh { s with read := s.read + 1 } := f
    exact ⟨{ s with read := s.read + 1 }, by rw [e1], e2, h.rest, h2, .inr ⟨nf, by show s.read + 1 + k ≤ 216; omega⟩⟩
end

/-- What stays fixed in a run: the model's trees, its hash, the key of the proof, and the tie of the hash to the code's
calls. Tree 0 has a key of its own. -/
structure Ctx where
  F : Frame
  hw : F.hw = hw
  g : Cell (Srt (F := F)) → Val
  key : Fin 8 → Word
  rounds : RoundsBy (F := F) X.sha512 roundLabel key g
  trees : ∀ t, t ≠ 0 → TreeBy (F := F) X.sha512 treeLabel key g t
abbrev St (c : Ctx) : Type := Refine.Flat203.St (F := c.F)
/-- The words of the proof that are not read yet. -/
abbrev St.left {c : Ctx} (s : St c) : List Word := Refine.Flat203.St.rest (F := c.F) s
def tape (c : Ctx) : Tape (St c) L := Refine.Flat203.tapeWhole (F := c.F) c.g nw ofWords
/-- The words that a run may draw after new words, and the words of a coin and of a map. -/
abbrev cap : ℕ := 208
@[inherit_doc cap]
abbrev wE : ℕ := nw
@[inherit_doc cap]
abbrev wMap : ℕ := 0
/-- The grinding values that the reader takes, and the words left to draw after them. -/
abbrev GrindOk (b : ℕ) : Prop := b ≤ 56
@[inherit_doc GrindOk]
abbrev SubOk (_ : ℕ) : Prop := True
@[inherit_doc GrindOk]
abbrev afterGrind (b k : ℕ) : ℕ := if b = 0 then k else 207
@[inherit_doc GrindOk]
abbrev afterSub (k : ℕ) : ℕ := k
/-- The reader stands for s, k more words can be drawn, and a more words can be absorbed from outside the proof. -/
def Rep (c : Ctx) (a k : ℕ) (tr : Reader) (s : St c) (m : Prop) : Prop := Stands (F := c.F) c.key a k tr s ∧ ¬ m
/-- The map of the code stands for f. -/
def IsMap (mp : Map) (f : L → L) : Prop := ∀ x, transcript.whole.Map.of mp x ⦃ r => toL r = f (toL x) ⦄
/-- The slice holds the words l, which are n. -/
abbrev AreWords (n : ℕ) (w : Slice U64) (l : List Word) : Prop := wds w.val = l ∧ w.length = n

variable {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

theorem Rep.mono {a' k' : ℕ} (h : Rep c a k tr s m) (ha : a' ≤ a) (hk : k' ≤ k) : Rep c a' k' tr s m := by
  exact ⟨h.1.mono (F := c.F) ha hk, h.2⟩
theorem Rep.keep {s' : St c} {a' k' : ℕ} {tr' : Reader} (h : Rep c a k tr s m)
    (h' : Stands (F := c.F) c.key a' k' tr' s') : Rep c a' k' tr' s' (m ∨ False) := ⟨h', by simpa using h.2⟩

/-- The state at the start: the statement's words are absorbed. -/
def started (c : Ctx) (b : Cls) (known proof : List Word) : St c :=
  Refine.Flat203.St.mk (F := c.F) (Aggregate.Flat3.Link.mk (F := c.F) b none 0 known) 0 proof
theorem keyed_spec (b : U8) (ws proof : Slice U64) (hk : c.key = eight X.sha512 (keyBytes keyLabel (byte b) (wds ws.val)))
    (h3 : ws.length + proof.length + a ≤ Nw) :
    transcript.whole.Reader.keyed b ws proof ⦃ tr => Rep c a cap tr (started c (byte b) (wds ws.val) (wds proof.val)) False ⦄ := by
  let _ := c.F
  unfold transcript.whole.Reader.keyed transcript.whole.Reader.absorb
  step with statement_key_spec b ws (by simp only [Slice.length] at h3; omega) as ⟨d, hd⟩
  step with keyed_spec' d b as ⟨ch, hc⟩
  step with absorb_words_spec hc ws (by simp only [List.length_nil]; omega) as ⟨ch', hc'⟩
  rw [hd, ← hk] at hc'
  have hf : Refine.Flat203.St.fresh (started c (byte b) (wds ws.val) (wds proof.val)) := .inr rfl
  refine ⟨⟨hc', rfl, ?_, .inl ⟨hf, le_rfl⟩⟩, id⟩
  show (wds ws.val).length + (wds proof.val).length + a ≤ _
  simpa using h3

theorem hints_spec (h : Rep c a k tr s m) (n : Usize) :
    tr.hints n ⦃ r tr' => Agrees (Rep c a k) m (AreWords n.val) r tr' ((tape c).hint n.val s) ⦄ := by
  refine WP.spec_mono (h.1.hints (F := c.F) n) ?_
  rintro ⟨r, tr'⟩ hr
  simp only [tape, Refine.Flat203.tapeWhole, Refine.Flat203.hint] at hr ⊢
  split_ifs at hr ⊢
  · obtain ⟨w, rfl, h1, h2, h3⟩ := hr
    exact ⟨⟨h1, h2⟩, (h.keep h3).mono (by omega) le_rfl⟩
  · obtain ⟨e, rfl⟩ := hr
    trivial
theorem absorb_spec (w : Slice U64) (h : Rep c (a + w.length) k tr s m) (hw : 1 ≤ w.length) :
    tr.absorb w ⦃ tr' => Returns (Rep c a cap) m (fun _ _ => True) () tr' ((tape c).absorb (wds w.val) s) ⦄ :=
  WP.spec_mono (h.1.absorb (F := c.F) w hw) fun _ h' => ⟨_, _, _, rfl, trivial, h.keep h'⟩
theorem words_spec (h : Rep c a k tr s m) (n : Usize) (hn : 1 ≤ n.val) :
    tr.words n ⦃ r tr' => Agrees (Rep c a cap) m (AreWords n.val) r tr' ((tape c).words n.val s) ⦄ := by
  let _ := c.F
  unfold transcript.whole.Reader.words
  step with h.1.hints n as ⟨r, tr1, hr⟩
  simp only [tape, Refine.Flat203.tapeWhole, Refine.Flat203.words]
  split_ifs at hr with hc
  · obtain ⟨w, rfl, h1, h2, h3⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    step with Stands.absorb w (a := a) (k := k) (s := { s with rest := s.left.drop n.val }) (by rw [h2]; exact h3) (by omega)
      as ⟨tr2, h4⟩
    refine Agrees.after (a := Refine.Flat203.hint n.val) (if_pos hc) (Agrees.after (a := Refine.Flat203.absorb _) rfl
      (Agrees.pure ⟨h1, h2⟩ ⟨h1 ▸ h4, by simpa using h.2⟩))
  · obtain ⟨e, rfl⟩ := hr
    simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Agrees.err.2 (Soft.bind_none (a := Refine.Flat203.hint n.val) (if_neg hc) _)
theorem array_spec (h : Rep c a k tr s m) (N : Usize) (hn : 1 ≤ N.val) : transcript.whole.Reader.array N tr ⦃ r tr' =>
    Agrees (Rep c a cap) m (fun x l => wds x.val = l) r tr' ((tape c).words N.val s) ⦄ := by
  unfold transcript.whole.Reader.array
  step with words_spec h N hn as ⟨r, tr1, hr⟩
  cases r with
  | Err e => simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]; exact Agrees.err.2 (Agrees.err.1 hr)
  | Ok w =>
    obtain ⟨y, s', m', e, ⟨h1, h2⟩, h3⟩ := Agrees.ok.1 hr
    simp only [branch_ok, bind_tc_ok]
    step as ⟨t, back, ht, hb⟩
    step as ⟨t1, h4⟩
    refine Agrees.ok.2 ⟨y, s', m', e, ?_, h3⟩
    show wds (back t1).val = y
    rw [← h1, hb, h4, Array.from_slice_val _ _ (by simpa using h2)]
theorem read_root_spec (h : Rep c a k tr s m) :
    tr.read_root ⦃ r tr' => Agrees (Rep c a cap) m (fun x l => wds x.val = l) r tr' ((tape c).words hw s) ⦄ :=
  array_spec h HW (by decide)

/-- A step that reads words and maps them. -/
theorem Agrees.mapped {α β A : Type} {R : β → A → Prop} {Q : α → List Word → Prop} {p : Soft (St c) (List Word)}
    {f : List Word → A} {x : α} {y : β} {tr' : Reader} {Rp : Reader → St c → Prop → Prop}
    (h : Agrees Rp m Q (.Ok x : core.result.Result α Refusal) tr' (p s)) (hR : ∀ l, Q x l → R y (f l)) :
    Agrees Rp m R (.Ok y : core.result.Result β Refusal) tr' ((p >>= fun l => pure (f l)) s) :=
  let ⟨_, _, _, e, h1, h2⟩ := Agrees.ok.1 h; Agrees.after e (Agrees.pure (hR _ h1) h2)
omit X in
theorem array_word {n : Usize} (x : Array U64 n) {i : ℕ} (hi : i < n.val) : (wds x.val).getD i 0 = wd x.val[i]! := by
  rw [wds_getD _ (by simpa using hi), getElem!_pos]
omit X in
theorem toL_words (x : e.E) : toL x = ofWords (wordsAt (wds x.val) 0) :=
  ofWords_congr fun l hl => by rw [wordsAt, Nat.zero_add, array_word (n := NW) x hl]

theorem read_e_spec (h : Rep c a k tr s m) :
    tr.read_e ⦃ r tr' => Agrees (Rep c a cap) m IsL r tr' ((tape c).readE s) ⦄ := by
  unfold transcript.whole.Reader.read_e
  step with array_spec h NW (by decide) as ⟨r, tr1, hr⟩
  cases r with
  | Err e => simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]; exact Agrees.stop hr
  | Ok w =>
    simp only [branch_ok, bind_tc_ok, WP.spec_ok]
    exact Agrees.mapped hr fun l e => e ▸ toL_words w
theorem read_es_spec (h : Rep c a k tr s m) (N : Usize) (h1 : 1 ≤ N.val) (hN : N.val ≤ 64) :
    transcript.whole.Reader.read_es N tr ⦃ r tr' =>
      Agrees (Rep c a cap) m (fun x y => Pt IsL x.val N.val y) r tr' ((tape c).readEs N.val s) ⦄ := by
  have hW := WORDS'_val
  unfold transcript.whole.Reader.read_es
  simp only [nw] at hW
  step as ⟨i, hi⟩
  have hi' : i.val = nw * N.val := by rw [hi, hW]
  step with words_spec h i (by simp only [nw] at hi'; omega) as ⟨r, tr1, hr⟩
  rw [hi'] at hr
  cases r with
  | Err e => simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]; exact Agrees.stop hr
  | Ok w =>
    simp only [branch_ok, bind_tc_ok]
    obtain ⟨_, _, _, -, ⟨-, hl⟩, -⟩ := Agrees.ok.1 hr
    step with in_turn_spec N w hl as ⟨x, hx⟩
    exact Agrees.mapped hr fun l e => ⟨by simp, fun j hj => by simp only [if_pos hj]; rw [← e.1]; exact hx j hj⟩
theorem read_whole_spec (h : Rep c a k tr s m) (N : Usize) (h1 : 1 ≤ N.val) (hN : N.val ≤ 64) :
    transcript.whole.Reader.read_whole N tr ⦃ r tr' =>
      Agrees (Rep c a cap) m (fun x y => Pt IsL x.val N.val y) r tr' ((tape c).readWholes N.val s) ⦄ :=
  read_es_spec h N h1 hN
theorem read_list_spec (h : Rep c a k tr s m) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val ≤ 2 ^ 20) :
    tr.read_list n ⦃ r tr' => Agrees (Rep c a cap) m (fun x y => Pt IsL x.val n.val y) r tr' ((tape c).readList n.val s) ⦄ := by
  have hW := WORDS'_val
  have := Rust.usize_big
  unfold transcript.whole.Reader.read_list
  simp only [nw] at hW
  step as ⟨i, hi⟩
  have hi' : i.val = nw * n.val := by rw [hi, hW]
  step with words_spec h i (by simp only [nw] at hi'; omega) as ⟨r, tr1, hr⟩
  rw [hi'] at hr
  cases r with
  | Err e => simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]; exact Agrees.stop hr
  | Ok w =>
    simp only [branch_ok, bind_tc_ok]
    obtain ⟨_, _, _, -, ⟨-, hl⟩, -⟩ := Agrees.ok.1 hr
    step with by_limbs_spec w n hl as ⟨x, hx⟩
    exact Agrees.mapped hr fun l e => hx.congr fun j hj => by simp only [if_pos hj]; rw [← e.1]; rfl
theorem read_f_spec (h : Rep c a k tr s m) :
    tr.read_f ⦃ r tr' => Agrees (Rep c a cap) m IsF r tr' ((tape c).readOf A s) ⦄ := by
  unfold transcript.whole.Reader.read_f
  step with array_spec h 5#usize (by decide) as ⟨r, tr1, hr⟩
  cases r with
  | Err e => simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]; exact Agrees.stop hr
  | Ok w =>
    simp only [branch_ok, bind_tc_ok]
    step with fq_from_words_spec w as ⟨x, hx⟩
    refine Agrees.mapped hr fun l e => ?_
    rwa [← e, funext fun i : Fin A.reads => array_word w (i := i.val) i.isLt]
theorem read_fp_spec (h : Rep c a k tr s m) :
    tr.read_fp ⦃ r tr' => Agrees (Rep c a cap) m IsG r tr' ((tape c).readOf B s) ⦄ := by
  unfold transcript.whole.Reader.read_fp
  step with array_spec h 5#usize (by decide) as ⟨r, tr1, hr⟩
  cases r with
  | Err e => simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]; exact Agrees.stop hr
  | Ok w =>
    simp only [branch_ok, bind_tc_ok]
    step with fp_from_words_spec w as ⟨x, hx, _⟩
    refine Agrees.mapped hr fun l e => ?_
    rwa [← e, funext fun i : Fin B.reads => array_word w (i := i.val) i.isLt]

/-! ## Draws -/

/-- The next drawn word. -/
def nextWord (c : Ctx) : Soft (St c) Word := Refine.Flat203.word (F := c.F) c.g
theorem bare_succ (n : ℕ) : (tape c).bare (n + 1) = (tape c).bare n >>= fun l => nextWord c >>= fun w => pure (l ++ [w]) := rfl
theorem word_spec (h : Rep c a (k + 1) tr s m) :
    tr.draw ⦃ x tr' => Returns (Rep c a k) m (fun x w => wd x = w) x tr' (nextWord c s) ⦄ :=
  WP.spec_mono (h.1.draw (F := c.F) c.rounds) fun _ ⟨_, e, h'⟩ => ⟨_, _, _, e, rfl, h.keep h'⟩
/-- One more turn of a loop that draws. -/
theorem Returns.more {β γ A B C : Type} {R : β → B → Prop} {S : γ → C → Prop} {p : Soft (St c) A}
    {q : Soft (St c) B} {f : A → B → C} {y : β} {z : γ} {u : A} {s' : St c} {m' : Prop} {tr' : Reader}
    {Rp : Reader → St c → Prop → Prop} (e : p s = some (u, s', m')) (h : Returns Rp (m ∨ m') R y tr' (q s'))
    (hS : ∀ v, R y v → S z (f u v)) : Returns Rp m S z tr' ((p >>= fun u => q >>= fun v => pure (f u v)) s) :=
  let ⟨_, _, _, e', h1, h2⟩ := h; Returns.after e (Returns.after e' (Returns.pure (hS _ h1) h2))
theorem draw_spec (h : Rep c a (k + 1) tr s m) :
    tr.draw ⦃ x tr' => Returns (Rep c a k) m (fun x l => [wd x] = l) x tr' ((tape c).bare 1 s) ⦄ :=
  WP.spec_mono (word_spec h) fun _ ⟨_, _, _, e, h1, h2⟩ =>
    Returns.after (a := pure []) rfl (Returns.after e (Returns.pure (by rw [← h1]; rfl) (by simpa using h2)))
theorem draws_spec (N : Usize) (h : Rep c a (k + N.val) tr s m) : transcript.whole.Reader.draws N tr ⦃ x tr' =>
    Returns (Rep c a k) m (fun x l => wds x.val = l) x tr' ((tape c).bare N.val s) ⦄ := by
  unfold transcript.whole.Reader.draws transcript.whole.Reader.draws_loop
  refine WP.spec_bind (Rust.range_loop _ N.val (fun i (x : Reader × Array U64 N) =>
    Returns (Rep c a (k + (N.val - i))) m (fun (x : Array U64 N) l => wds (x.val.take i) = l) x.2 x.1 ((tape c).bare i s))
    (fun y : _ × _ × Array U64 N => Returns (Rep c a k) m (fun (x : Array U64 N) l => wds x.val = l) y.2.2 ⟨y.1, y.2.1⟩ ((tape c).bare N.val s)) _ _ rfl (by simp)
    (Returns.pure rfl h) ?_ ?_) fun ⟨_, _, _⟩ hy => (WP.spec_ok _).2 hy
  · rintro i it it' ⟨t, x⟩ hi e ⟨l, s', m', e', h1, h2⟩
    simp only [transcript.whole.Reader.draws_loop.body, e, bind_tc_ok]
    step with word_spec (k := k + (N.val - (i.val + 1))) (h2.mono le_rfl (by omega)) as ⟨w, t', hw⟩
    step as ⟨x', hx⟩
    refine ⟨_, rfl, Returns.more e' hw fun v hv => ?_⟩
    have hl : i.val < x.val.length := by simpa using hi
    rw [← h1, ← hv, hx, Array.set_val_eq, List.take_succ_eq_append_getElem (by simpa using hi), List.take_set_of_le le_rfl]
    simp [wds]
  · rintro it ⟨t, x⟩ e hI
    simp only [transcript.whole.Reader.draws_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, hI.mono (fun l hl => ?_) fun _ _ h => h.mono le_rfl (by omega)⟩
    rwa [List.take_of_length_le (by simp)] at hl
theorem Returns.mapped {α β A : Type} {R : β → A → Prop} {Q : α → List Word → Prop} {p : Soft (St c) (List Word)}
    {f : List Word → A} {x : α} {y : β} {tr' : Reader} {Rp : Reader → St c → Prop → Prop}
    (h : Returns Rp m Q x tr' (p s)) (hR : ∀ l, Q x l → R y (f l)) : Returns Rp m R y tr' ((p >>= fun l => pure (f l)) s) :=
  let ⟨_, _, _, e, h1, h2⟩ := h; Returns.after e (Returns.pure (hR _ h1) h2)

theorem draw_e_spec (h : Rep c a (k + wE) tr s m) :
    tr.draw_e ⦃ x tr' => Returns (Rep c a k) m IsL x tr' ((tape c).drawE s) ⦄ := by
  unfold transcript.whole.Reader.draw_e
  step with draws_spec NW h as ⟨x, tr1, hx⟩
  exact Returns.mapped hx fun l e => e ▸ toL_words x
theorem draw_whole_spec (h : Rep c a (k + nw) tr s m) :
    tr.draw_whole ⦃ x tr' => Returns (Rep c a k) m IsL x tr' ((tape c).drawWhole s) ⦄ := draw_e_spec h
theorem draw_map_spec (h : Rep c a (k + wMap) tr s m) :
    tr.draw_map ⦃ x tr' => Returns (Rep c a k) m IsMap x tr' ((tape c).drawMap s) ⦄ :=
  (WP.spec_ok _).2 (Returns.pure (fun _ => (WP.spec_ok _).2 rfl) h)
theorem draw_f_spec (h : Rep c a (k + dq) tr s m) :
    tr.draw_f ⦃ x tr' => Returns (Rep c a k) m IsF x tr' ((tape c).drawOf A s) ⦄ := by
  unfold transcript.whole.Reader.draw_f
  step with draws_spec 9#usize h as ⟨w, tr1, hw⟩
  step with from_draw_spec w as ⟨x, hx⟩
  refine Returns.mapped hw fun l e => ?_
  rwa [← e, funext fun i : Fin A.draws => array_word w (i := i.val) i.isLt]
theorem draw_fp_spec (h : Rep c a (k + dp) tr s m) :
    tr.draw_fp ⦃ x tr' => Returns (Rep c a k) m IsG x tr' ((tape c).drawOf B s) ⦄ := by
  unfold transcript.whole.Reader.draw_fp
  step with draws_spec 5#usize h as ⟨w, tr1, hw⟩
  step with fp_from_words_spec w as ⟨x, _, hx, _⟩
  refine Returns.mapped hw fun l e => ?_
  rwa [← e, funext fun i : Fin B.draws => array_word w (i := i.val) i.isLt]

omit X in
theorem draw_room {d n i : ℕ} (hi : i < n) : k + d * (n - (i + 1)) + d ≤ k + d * (n - i) := by
  rw [show n - i = n - (i + 1) + 1 by omega, Nat.mul_succ, Nat.add_assoc]
theorem Rep.few {d n : ℕ} (h : Rep c a (k + d * n) tr s m) (hd : 1 ≤ d) : n ≤ 216 := by
  have := Nat.le_mul_of_pos_left n hd
  rcases h.1.left (F := c.F) with x | x <;> omega
theorem draw_es_spec (n : Usize) (h : Rep c a (k + wE * n.val) tr s m) :
    tr.draw_es n ⦃ x tr' => Returns (Rep c a k) m (fun x y => Pt IsL x.val n.val y) x tr' (many (tape c).drawE n.val s) ⦄ := by
  have hn := h.few (by decide)
  unfold transcript.whole.Reader.draw_es transcript.whole.Reader.draw_es_loop
  refine WP.spec_bind (Rust.range_loop _ n.val (fun i (x : Reader × alloc.vec.Vec e.E) =>
    Returns (Rep c a (k + wE * (n.val - i))) m (fun (x : alloc.vec.Vec e.E) y => Pt IsL x.val i y) x.2 x.1 (many (tape c).drawE i s))
    (fun y : _ × _ × alloc.vec.Vec e.E => Returns (Rep c a k) m (fun (x : alloc.vec.Vec e.E) y => Pt IsL x.val n.val y) y.2.2
      ⟨y.1, y.2.1⟩ (many (tape c).drawE n.val s)) _ _ rfl
    (by simp) (Returns.pure Pt.nil h) ?_ ?_) fun ⟨_, _, _⟩ hy => (WP.spec_ok _).2 hy
  · rintro i it it' ⟨t, x⟩ hi e ⟨l, s', m', e', h1, h2⟩
    have hl : x.val.length = i.val := h1.1
    simp only [transcript.whole.Reader.draw_es_loop.body, e, bind_tc_ok]
    step with draw_e_spec (h2.mono le_rfl (draw_room hi)) as ⟨w, t', hw⟩
    step as ⟨x', hx⟩
    exact ⟨_, rfl, Returns.more e' hw fun v hv => hx ▸ h1.push hv⟩
  · rintro it ⟨t, x⟩ e hI
    simp only [transcript.whole.Reader.draw_es_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI.mono (fun _ => id) fun _ _ h => h.mono le_rfl (by omega)⟩
theorem draw_fs_spec (n : Usize) (h : Rep c a (k + dq * n.val) tr s m) : primes.draw_fs tr n ⦃ x tr' =>
    Returns (Rep c a k) m (fun x y => Pt IsF x.val n.val y) x tr' (many ((tape c).drawOf A) n.val s) ⦄ := by
  have hn := h.few (by decide)
  unfold primes.draw_fs primes.draw_fs_loop
  refine WP.spec_bind (Rust.range_loop _ n.val (fun i (x : Reader × alloc.vec.Vec fq.F) =>
    Returns (Rep c a (k + dq * (n.val - i))) m (fun (x : alloc.vec.Vec fq.F) y => Pt IsF x.val i y) x.2 x.1 (many ((tape c).drawOf A) i s))
    (fun y : _ × _ × alloc.vec.Vec fq.F => Returns (Rep c a k) m (fun (x : alloc.vec.Vec fq.F) y => Pt IsF x.val n.val y) y.2.2
      ⟨y.1, y.2.1⟩ (many ((tape c).drawOf A) n.val s)) _ _
    rfl (by simp) (Returns.pure Pt.nil h) ?_ ?_) fun ⟨_, _, _⟩ hy => (WP.spec_ok _).2 hy
  · rintro i it it' ⟨t, x⟩ hi e ⟨l, s', m', e', h1, h2⟩
    have hl : x.val.length = i.val := h1.1
    simp only [primes.draw_fs_loop.body, e, bind_tc_ok]
    step with draw_f_spec (h2.mono le_rfl (draw_room hi)) as ⟨w, t', hw⟩
    step as ⟨x', hx⟩
    exact ⟨_, rfl, Returns.more e' hw fun v hv => hx ▸ h1.push hv⟩
  · rintro it ⟨t, x⟩ e hI
    simp only [primes.draw_fs_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI.mono (fun _ => id) fun _ _ h => h.mono le_rfl (by omega)⟩
omit X in
/-- The first n entries stand for the first n values. -/
def Bases {N : Usize} (n : ℕ) (x : Array e.E N) (y : ℕ → L) : Prop := ∀ t < n, toL x.val[t]! = y t
omit X in
theorem Bases.set {N : Usize} {i : Usize} {x : Array e.E N} {y : ℕ → L} {w : e.E} {v : L} (h : Bases i.val x y) (hi : i.val < N.val)
    (hv : toL w = v) : Bases (i.val + 1) (x.set i w) (Function.update y i.val v) := fun j hj => by
  have hl : x.val.length = N.val := by simp
  rw [Array.set_val_eq, Function.update_apply, getElem!_pos _ j (by rw [List.length_set]; omega), List.getElem_set]
  by_cases c : j = i.val
  · rw [if_pos c.symm, if_pos c, hv]
  · rw [if_neg (Ne.symm c), if_neg c, ← h j (by omega), getElem!_pos]
theorem draw_generators_spec (n : Usize) (hn : n.val ≤ dq + dp) (h : Rep c a (k + nw * n.val) tr s m) :
    link.draw_generators tr n ⦃ x tr' => Returns (Rep c a k) m (fun x y => ∀ t < n.val, toL x.val[t]! = y t) x tr'
      (many (tape c).drawWhole n.val s) ⦄ := by
  unfold link.draw_generators link.draw_generators_loop
  refine WP.spec_bind ONE_spec fun one _ => ?_
  refine WP.spec_bind (Pₘ := fun y => Returns (Rep c a k) m (Bases n.val) y.2.2 ⟨y.1, y.2.1⟩
    (many (tape c).drawWhole n.val s)) ?_ ?_
  swap
  · rintro ⟨_, _, _⟩ hy
    refine (WP.spec_ok _).2 ?_
    simp only [WP.uncurry']
    exact hy.mono (fun _ h => h) fun _ _ h => h
  refine Rust.range_loop _ n.val (fun i (x : Reader × _) =>
    Returns (Rep c a (k + nw * (n.val - i))) m (Bases i) x.2 x.1 (many (tape c).drawWhole i s)) _ _ _ rfl (by simp)
    (Returns.pure (fun _ h => absurd h (Nat.not_lt_zero _)) h) ?_ ?_
  · rintro i it it' ⟨t, x⟩ hi e ⟨l, s', m', e', h1, h2⟩
    have hl : i.val < 14 := hi.trans_le hn
    simp only [link.draw_generators_loop.body, e, bind_tc_ok]
    step with draw_whole_spec (h2.mono le_rfl (draw_room hi)) as ⟨w, t', hw⟩
    step as ⟨x', hx⟩
    exact ⟨_, rfl, Returns.more e' hw fun v hv => hx ▸ Bases.set h1 hl hv⟩
  · rintro it ⟨t, x⟩ e hI
    simp only [link.draw_generators_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI.mono (fun _ => id) fun _ _ h => h.mono le_rfl (by omega)⟩

/-! ## Nonces and the end -/

omit X in
theorem passes_iff {b w : ℕ} (hb : b ≤ 56) : b ≤ (List.range 64).findIdx w.testBit ↔ passes b w := by
  have e : passes b w ↔ ∀ j < b, w.testBit j = false := by
    rw [passes, Nat.mod_eq_of_lt (by omega : b < 64), Nat.div_eq_of_lt (by omega : b < 64),
      and_iff_left (show w / 2 ^ b % 256 < eighths 0 from Nat.mod_lt _ (by norm_num))]
    refine ⟨fun h j hj => ?_, fun h => Nat.eq_of_testBit_eq fun j => ?_⟩
    · have := congrArg (·.testBit j) h
      simpa [hj] using this
    · by_cases c : j < b <;> simp [c, h]
  rw [e]
  refine ⟨fun h j hj => ?_, fun h => Nat.le_of_not_lt fun c => ?_⟩
  · simpa using List.not_of_lt_findIdx (hj.trans_le h)
  · have := List.findIdx_getElem (p := w.testBit) (xs := List.range 64) (w := by simp; omega)
    simp [h _ c] at this
theorem grind_spec (h : Rep c a k tr s m) (b : U32) (hb : GrindOk b.val) :
    tr.grind b ⦃ r tr' => Agrees (Rep c a (afterGrind b.val k)) m (fun _ _ => True) r tr' ((tape c).grind b.val s) ⦄ := by
  have eg : (tape c).grind b.val = if b.val = 0 then pure () else
    (tape c).words 1 >>= fun _ => nextWord c >>= fun w => Soft.need (passes b.val w) := rfl
  unfold transcript.whole.Reader.grind afterGrind
  rw [eg]
  split
  · rename_i e
    have e' : b.val = 0 := by rw [e]; rfl
    rw [if_pos e', if_pos e']
    refine (WP.spec_ok _).2 ?_
    simp only [WP.uncurry']
    exact Agrees.pure trivial h
  · rename_i e
    have e' : ¬ b.val = 0 := fun x => e (UScalar.eq_of_val_eq x)
    rw [if_neg e', if_neg e']
    step with words_spec h 1#usize le_rfl as ⟨r, tr1, hr⟩
    cases r with
    | Err e => simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok, WP.uncurry']; exact Agrees.stop hr
    | Ok w =>
      obtain ⟨y, s1, m1, e1, -, h1⟩ := Agrees.ok.1 hr
      simp only [branch_ok, bind_tc_ok]
      step with word_spec (k := 207) h1 as ⟨x, tr2, hx⟩
      obtain ⟨v, s2, m2, e2, hv, h2⟩ := hx
      step as ⟨z, hz⟩
      rw [need_eq]
      simp only [bind_tc_ok, WP.spec_ok, WP.uncurry']
      refine Agrees.after e1 (Agrees.after e2 ?_)
      have ep : (z ≥ b) ↔ passes b.val v := by rw [← hv, wd_val, ← passes_iff hb, ← hz]; rfl
      by_cases p : passes b.val v
      · rw [Soft.need_pos p, if_pos (by simpa using ep.2 p)]; exact Agrees.pure trivial h2
      · rw [Soft.need_neg p, if_neg (by simpa using mt ep.1 p)]; trivial
theorem grind_subfield_spec (h : Rep c a k tr s m) (b : U32) (_ : SubOk b.val) :
    tr.grind_subfield b ⦃ r tr' => Agrees (Rep c a (afterSub k)) m (fun _ _ => True) r tr' ((tape c).grindSub b.val s) ⦄ := by
  refine (WP.spec_ok _).2 ?_
  simp only [WP.uncurry']
  exact Agrees.pure trivial h
theorem finish_spec (h : Rep c a k tr s m) : tr.finish ⦃ r => match r with
    | .Ok _ => ¬ m ∧ s.left = []
    | .Err _ => ¬ (¬ m ∧ s.left = []) ⦄ := by
  have e : s.left = wds tr.rest.val := (h.1.rest (F := c.F)).symm
  unfold transcript.whole.Reader.finish
  step as ⟨b, hb⟩
  rw [need_eq, WP.spec_ok, e]
  cases b <;> simp_all [wds, h.2]

/-- Calls under the start give the digests of the tree with this number. -/
def StartIs (c : Ctx) (start : oracle.plain.keyed.Start) (tree : U8) : Prop :=
  TreeBy (F := c.F) X.sha512 (labelOf start) (fn start.key) c.g (byte tree)
theorem tree_start_spec (h : Rep c a k tr s m) : tr.tree_start ⦃ start => ∀ tree, tree.val ≠ 0 → StartIs c start tree ⦄ := by
  refine (WP.spec_ok _).2 fun t ht => ?_
  have e : fn tr.chain.key = c.key := (h.1.chain (F := c.F)).1
  show TreeBy (F := c.F) X.sha512 treeLabel (fn tr.chain.key) c.g (byte t)
  rw [e]
  exact c.trees _ fun x => ht (congrArg Fin.val x)

end Refine.FlatRegistered.Code
