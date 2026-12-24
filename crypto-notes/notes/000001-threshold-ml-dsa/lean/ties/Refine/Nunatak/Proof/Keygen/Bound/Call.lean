import Refine.Nunatak.Proof.Keygen.Bound.Same
import Refine.Nunatak.Proof.Keygen.Bound.Returns
/-! # The public call on the input of a live party, against the model's step -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (Tables Points Takes Rec Phase ev ans Stepped hashesAt seedAt senders broadcast travelled onto slice value_of_spec)
open Linked (Outside Identity called)
open Engine.Keygen.Bind (Note Checks Sent)

variable {B : Hashes} {Yb : Type} {C : Outside B} {T : Tables B} {F : Str32 → Name → Rec Yb × KRec field}
  {c : Party} {keys : Identity} {w : World B} {N : List Game.Note} {rs : Runs B Yb} {t : Table B} {n : Game.Note}
  {r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)} {i : Party}
section Marked
variable {bad : Option (Msg field (kem B))} {peer : Option (Hello (kem B))} {d : Str64} {src : Option ℕ} {o : Option (Sent field (kem B))}
variable (c keys r i bad peer) in
/-- The digest that party i forms in round 1. -/
def formed : Str64 := digest B keys r.note.roles fun j =>
  (if j = i then r.note.own i else if j = c then Engine.Keygen.Bind.helloOf bad else peer).getD default
theorem marked_formed (old : Formed keys r.note) (new : (r.run.party i).stage = 1 → o.isSome →
    let hs (j : Party) := (if j = i then r.note.own i else if j = c then Engine.Keygen.Bind.helloOf bad else peer).getD default
    str64 (formed c keys r i bad peer) = B.sha (runInput (roleByte r.note.roles) (identityKeys keys) (helloBytes B <| hs ·)) ∧
      ∀ j : Party, (hs j).2.length = 2 - j.val) : Formed keys (marked c keys rs r i bad peer d src o).2 := by
  unfold marked
  dsimp only
  split
  swap
  · split
    · exact old
    · split <;> exact old
  intro j g e
  unfold hashed
  by_cases a : j = i
  · subst a
    simp only [update_self] at e ⊢
    split at e
    · exact Option.some.inj e ▸ new ‹_› ‹_›
    · cases e
  · simp only [update_of_ne a] at e ⊢
    exact old j g e
theorem marked_fst : (marked c keys rs r i bad peer d src o).1 =
    o.map (·, if (r.run.party i).stage = 1 then some (formed c keys r i bad peer) else none) := by
  unfold marked
  dsimp only
  split
  · cases o <;> rfl
  · rfl
theorem marked_own : (marked c keys rs r i bad peer d src o).2.own i = if (r.run.party i).stage = 0 then
    Engine.Keygen.Bind.helloOf ((o.bind (· c)).bind Sum.getLeft?) else r.note.own i := by
  unfold marked
  dsimp only
  split
  · rw [if_neg (show ¬ (r.run.party i).stage = 0 by omega)]
  split
  · exact update_self ..
  · split <;> rfl
theorem marked_digest : (marked c keys rs r i bad peer d src o).2.digest i = if (r.run.party i).stage = 1 then
    o.map fun _ => formed c keys r i bad peer else r.note.digest i := by
  unfold marked
  dsimp only
  split
  · refine (update_self ..).trans ?_
    cases o <;> rfl
  split
  · rfl
  · split <;> rfl
theorem marked_beside : Beside r i (marked c keys rs r i bad peer d src o).2 := by
  unfold marked
  dsimp only
  split
  · exact ⟨rfl, fun j a => ⟨rfl, update_of_ne a ..⟩⟩
  split
  · exact ⟨rfl, fun j a => ⟨update_of_ne a .., rfl⟩⟩
  · split <;> exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
end Marked
/-- The relay's reply to what party i sent in round s. -/
abbrev shown (i : Party) (s : ℕ) (y : Sent field (kem B) × Option Str64) : Bytes :=
  y.2.elim [] (headOf i <| str64 ·) ++ Game.joined i s y.1
variable (c keys) in
/-- The model's reply and note after a delivery of the bytes x in which party i sent o. -/
abbrev markOn (rs : Runs B Yb) (r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)) (i : Party) (x : Bytes) (src : Option ℕ)
    (o : Option (Sent field (kem B))) :=
  marked c keys rs r i (if (r.run.party i).stage = 1 then (heardIn B c r.run.roles i x).1 else some (boundIn B c r.run.roles i x).1)
    (heardIn B c r.run.roles i x).2 (boundIn B c r.run.roles i x).2 src o
theorem noted_eq (I : Inv C T c keys w N rs) (M : Match C T c keys t n r) (x src) (o : Option (Sent field (kem B)))
    (zero : (r.run.party i).stage = 0 → (o.map fun f => (read32 (Game.joined i 0 f), blocksAt (Game.joined i 0 f) 32 (2 - i.val))) =
      Engine.Keygen.Bind.helloOf ((o.bind (· c)).bind Sum.getLeft?)) :
    noted c (w.runs.map (·.note)) t.note i (r.run.party i).stage x src
      ((markOn c keys rs r i x src o).1.map (shown i (r.run.party i).stage)) = (markOn c keys rs r i x src o).2 := by
  rw [I.notes, M.note, marked_fst]
  unfold noted markOn marked
  dsimp only
  by_cases s : (r.run.party i).stage = 0
  · simp only [s, if_true, Nat.zero_ne_one, if_false, ← zero s, Option.map_map]
    rfl
  by_cases s' : (r.run.party i).stage = 1
  · simp only [s', if_true, Nat.one_ne_zero, if_false, M.roles]
    congr 2
    cases o
    · rfl
    · refine congrArg some ?_
      simp only [shown, Option.elim, headOf, List.append_assoc]
      rw [← List.append_assoc, List.drop_left' (label_length i), read64_str64, formed, M.roles]
  · simp only [s, s', if_false]
    refine if_congr (and_congr_right' (and_congr_right' (Eq.congr_left ?_))) rfl rfl
    unfold Engine.Keygen.Bind.named
    cases src
    · rfl
    · simp only [Option.bind_some, List.getElem?_map, Option.bind_map]
      rfl

variable [Fintype Yb] [Nonempty Yb] (G : ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs))
  (D : ∀ n cs own, let H := onto B (C.H T n cs)
    @BindCalls H (C.X T n cs) (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles)
  (P : Points B T) (K : Takes B) (E : Game.Expands B F) (k : Linked.Keyed keys)
include G D P K E k
theorem called_eq (I : Inv C T c keys w N rs) (M : Match C T c keys t n r) (z : i ≠ c) {x} (live : t.phase i = .live x) {bad : Bytes}
    (l : ¬ 2 ^ 30 ≤ bad.length) (src : Option ℕ) : let s := (r.run.party i).stage
    let o := stepOn T F c rs r i bad src
    let m := markOn c keys rs r i bad src (o.map fun o j => (o.1 j).map (travelled o.2 s j))
    ∃ u, called c C T keys t.toLinked i x bad ((replyIn c w i src).getD []) = some (m.1.map (shown i s), u) ∧
      Match C T c keys ⟨u, noted c (w.runs.map (·.note)) t.note i s bad src (m.1.map (shown i s))⟩
        (o.elim n fun _ => { n with stage := update n.stage i (s + 1) }) ⟨r.run.after i s o, m.2⟩ := by
  intro s o m
  letI := C.X T (t.fresh i) (t.coins i)
  obtain ⟨me, ρ, fit, -⟩ := M.game.self i z
  have ph := M.game.phase i z
  rw [show t.bare.phase i = .live x from live] at ph
  obtain ⟨X, going⟩ := ph
  obtain ⟨-, xs, l9, kept⟩ := X.place
  have ex := M.extra i z
  have facts : ∀ out st', o = some (out, st') → (∃ box, run (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i)
      (PState.step (r.run.party i) noExt expandA box) = some (out, st') ∧
        Stepped (ans T F (r.run.coins i)) (r.run.party i) box out st') ∧ Fit st' :=
    fun out st' e => let ⟨box, e⟩ := stepAt_some e
      ⟨⟨box, (Game.step_eq E M.game z box).trans e, Game.stepped _ e⟩, Game.fit_step fit e⟩
  have noted : noted c (w.runs.map (·.note)) t.note i s bad src (m.1.map (shown i s)) = m.2 := by
    refine noted_eq I M bad src _ fun s0 => ?_
    rcases e : o with _ | ⟨out, st'⟩
    · rfl
    obtain ⟨⟨box, e, -⟩, -⟩ := facts out st' e
    have a := (Game.cast_sealed e (by omega) P K (by omega) c (z.symm.trans_eq me.symm)).2.1
    rw [Game.reply_eq e (by omega), if_pos s0, me, s0] at a
    simp only [Option.map_some, Option.bind_some, s, s0]
    rw [a]
    rfl
  rw [noted]
  have stop (e : none = o) : Match C T c keys ⟨{ t.toLinked with phase := update t.phase i .stopped }, m.2⟩
      (o.elim n fun _ => { n with stage := update n.stage i (s + 1) }) ⟨r.run.after i s o, m.2⟩ := by
    have b : m.2.digest i = r.note.digest i := by
      rw [marked_digest, ← e]
      split
      · exact (Option.map_eq_none_iff.1 (ex.head.symm.trans (by rw [ex.early (by omega)]; rfl))).symm
      · rfl
    have := M.stop z kept s (m := m.2) marked_beside (marked_formed M.formed fun _ a => by rw [← e] at a; cases a)
      ⟨ex.fresh, fun a => (marked_own.trans (if_neg (by have : (r.run.party i).stage = 1 := a; omega))).trans (ex.own a), ex.early,
        b ▸ ex.head, b ▸ ex.bound⟩
    rw [← e]
    exact this
  have quiet (e : none = o) : m.1.map (shown i s) = none := by rw [marked_fst, ← e]; rfl
  have plain (one : ¬ (r.run.party i).stage = 1) (s8 : (r.run.party i).stage ≤ 8) {out st' x'} {reply : Bytes} (same : some (out, st') = o)
      (X' : Holds (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) x' st')
      (rep : reply = sealed (hashesAt C.toOutside T t.bare i) st' (r.run.party i).stage out) : some reply = m.1.map (shown i s) ∧
      Match C T c keys ⟨{ t.toLinked with
          phase := update t.phase i (.live x'), bound := update t.bound i none
          sent := update t.sent x.step.val (update (t.sent x.step.val) i (some reply)) }, m.2⟩
        (o.elim n fun _ => { n with stage := update n.stage i (s + 1) }) ⟨r.run.after i s o, m.2⟩ := by
    obtain ⟨⟨box, e, S⟩, fit'⟩ := facts out st' same.symm
    have top := S.stage.1
    have := M.live z P K e s8 going fit' X' ((if_neg one).trans rep) (m := m.2) (d := none) marked_beside
      (marked_formed M.formed fun a => absurd a one)
      ⟨S.same.2.2.1.trans ex.fresh, fun a => ?_, fun a => (if_neg one).trans (ex.early (by omega)),
        by rw [if_neg one, marked_digest, if_neg one]; exact ex.head, by omega⟩
    · refine ⟨?_, by rw [xs, ← same]; exact this⟩
      rw [marked_fst, if_neg one, ← same, rep, Game.reply_eq e s8, me]
      rfl
    · have s0 : (r.run.party i).stage = 0 := by omega
      have a := heard_zero (A := answers (hashesAt C.toOutside T t.bare i) _) s0 e (z.symm.trans_eq me.symm)
      rw [marked_own, if_pos s0, ← same, ← me, a, Option.map_some, Option.bind_some]
      dsimp only
      rcases out c with _ | _ | _ | _ <;> rfl
  obtain ⟨y, ey, by'⟩ := Game.slice_of_length (x := if x.step.val = 0 then [] else bad) (by split <;> [simp; omega])
  have unfolded : called c C T keys t.toLinked i x bad ((replyIn c w i src).getD []) =
    (slice (if x.step.val = 0 then [] else bad)).bind _ := rfl
  rw [unfolded, ey, Option.bind_some]
  clear unfolded
  by_cases one : x.step.val = 1
  · have s1 : (r.run.party i).stage = 1 := xs.symm.trans one
    rw [if_neg (by omega)] at by'
    have same : _ = o := same_one P K E M z s1 bad src (Keygen.early (hashesAt C.toOutside T t.bare i) x (r.run.party i))
    obtain ⟨v, ev', g⟩ := value_of_spec ((D _ _ _).bind x _ keys y X k.2)
    rw [if_neg (not_not.2 s1), if_neg (not_not.2 k.1), by'] at g
    rw [if_pos one, listed_bind, ev']
    change Gives v (next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i)
      (Keygen.early (hashesAt C.toOutside T t.bare i) x (r.run.party i)) bad) _ at g
    generalize next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i) _ _ = v' at g same
    rcases v with ⟨b, reply⟩ | _ <;> rcases v' with _ | ⟨out, st'⟩ <;> try exact g.elim
    swap
    · exact ⟨_, congrArg some (Prod.ext (quiet same).symm rfl), stop same⟩
    obtain ⟨⟨box, e, S⟩, fit'⟩ := facts out st' same.symm
    obtain ⟨X', s2, dg, rep⟩ := g
    have top := S.stage.1
    have hs (j : Party) : st'.heard₀ j = if j = i then r.note.own i else if j = c then Engine.Keygen.Bind.helloOf
        (if (r.run.party i).stage = 1 then (heardIn B c r.run.roles i bad).1 else some (boundIn B c r.run.roles i bad).1)
        else (heardIn B c r.run.roles i bad).2 := by
      have e₁ := same.trans (if_pos (.inl s1))
      rw [Engine.Keygen.Bind.given, if_pos s1, Option.bind_some] at e₁
      rw [heard_one s1 e₁.symm, me]
      split
      · rw [‹j = i›, ex.own s1]
      unfold Engine.Keygen.Wire.pairUp
      split
      · rfl
      · rw [if_pos ((Game.honest_cases z ‹_›).resolve_left ‹_›)]
        cases (heardIn B c r.run.roles i bad).2 <;> rfl
    have law (b ks f) : (onto B (C.H T (t.fresh i) (t.coins i))).sha (runInput b ks f) = B.sha (runInput b ks f) := by
      simp only [runInput, List.append_assoc]
      exact C.digest ..
    have dg' : bytes b.digest.val = B.sha (runInput (roleByte r.note.roles) (identityKeys keys) fun p =>
        helloBytes B ((st'.heard₀ p).getD default)) :=
      (dg.trans (law ..)).trans (by rw [show PState.roles _ = r.run.roles from ρ, M.roles]; rfl)
    have fd : bytes b.digest.val = str64 (formed c keys r i (if (r.run.party i).stage = 1 then (heardIn B c r.run.roles i bad).1
        else some (boundIn B c r.run.roles i bad).1) (heardIn B c r.run.roles i bad).2) := by
      simp only [formed, digest, ← hs]
      exact dg'.trans (str64_read64' (dg' ▸ by simp [bytes])).symm
    have rep' : bytes reply.val = headOf i (bytes b.digest.val) ++ sealed (hashesAt C.toOutside T t.bare i) st' 1 out :=
      rep.trans (congrArg (headOf · _ ++ _) me)
    have long : (headOf i (bytes b.digest.val)).length = 85 := head_length i (by simp [bytes])
    have := M.live z P K e (by omega) going fit' X' (y := bytes reply.val)
      (by rw [if_pos s1, rep', List.drop_left' long, s1]) (m := m.2) (d := some b.digest) marked_beside
      (marked_formed M.formed fun _ _ => by
        simp only [← hs]
        refine ⟨fd.symm.trans dg', fun j => ?_⟩
        obtain ⟨g, a, l, -⟩ := X'.hello j (.inr s2)
        rw [show st'.heard₀ j = some g from a]
        exact l)
      ⟨S.same.2.2.1.trans ex.fresh, by omega, by omega,
        by rw [if_pos s1, marked_digest, if_pos s1, ← same, Option.map_some, rep', List.take_left' long, fd]; rfl,
        fun _ => ⟨_, rfl, _, by rw [marked_digest, if_pos s1, ← same]; rfl, fd⟩⟩
    refine ⟨_, congrArg some (Prod.ext ?_ rfl), by rw [xs, ← same]; exact this⟩
    have re := Game.reply_eq e (by omega)
    rw [me] at re
    rw [marked_fst, if_pos s1, ← same]
    refine congrArg some (rep'.trans ?_)
    rw [fd, ← s1, re]
    rfl
  rw [if_neg one]
  by_cases two : x.step.val = 2
  · have s2 : (r.run.party i).stage = 2 := xs.symm.trans two
    rw [if_neg (by omega)] at by'
    obtain ⟨b, eb, d, ed, bd⟩ := ex.bound s2
    have same : _ = o := same_two E M z I s2 ed bad src (Keygen.early (hashesAt C.toOutside T t.bare i) x (r.run.party i))
    obtain ⟨y', ey', by''⟩ := Game.slice_of_length (x := (replyIn c w i src).getD []) (by
      have := reply_cases I z src
      rcases g : replyIn c w i src with _ | u <;> rw [g] at this
      · simp
      obtain ⟨_, -, -, a, -⟩ := this
      have := (third i c).isLt
      rw [List.length_drop] at a
      rw [Option.getD_some]
      omega)
    obtain ⟨v, ev', g⟩ := value_of_spec ((D _ _ _).checked ⟨x, b⟩ _ (if lower i = c then y else y') (if lower i = c then y' else y) X s2)
    rw [if_pos two, show t.toLinked.bound i = some b from eb, Option.bind_some, ey', Option.bind_some, ev']
    simp only [apply_ite (fun a : Slice U8 => bytes a.val), by', by'', bd] at g
    rw [show PState.me (r.run.party i) = i from me] at g
    change Gives v (unbound i (str64 d) _ _ >>= next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i)
      (Keygen.early (hashesAt C.toOutside T t.bare i) x (r.run.party i))) _ at g
    generalize (unbound i (str64 d) _ _ >>= next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i)
      (Keygen.early (hashesAt C.toOutside T t.bare i) x (r.run.party i))) = v' at g same
    rcases v with ⟨x', reply⟩ | _ <;> rcases v' with _ | ⟨out, st'⟩ <;> try exact g.elim
    swap
    · exact ⟨_, congrArg some (Prod.ext (quiet same).symm rfl), stop same⟩
    obtain ⟨a, b⟩ := plain (by omega) (by omega) same g.1 (s2 ▸ g.2)
    exact ⟨_, congrArg some (Prod.ext a rfl), b⟩
  rw [if_neg two]
  have other : ¬ ((r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2) := by omega
  have same : _ = o := same_other P K E M z other l9 bad src (Keygen.early (hashesAt C.toOutside T t.bare i) x (r.run.party i))
  rw [← xs, ← by'] at same
  by_cases nine : x.step.val = 9
  · have s9 : (r.run.party i).stage = 9 := xs.symm.trans nine
    obtain ⟨v, ev', g⟩ := value_of_spec ((G _ _).finish _ x _ y X)
    rw [if_pos s9] at g
    rw [if_pos nine, ev']
    change Gives v (next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i)
      (Keygen.early (hashesAt C.toOutside T t.bare i) x (r.run.party i)) (bytes y.val)) _ at g
    generalize next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i) _ _ = v' at g same
    rcases v with y' | _ <;> rcases v' with _ | ⟨out, st'⟩ <;> try exact g.elim
    swap
    · exact ⟨_, congrArg some (Prod.ext (quiet same).symm rfl), stop same⟩
    obtain ⟨⟨box, e, S⟩, fit'⟩ := facts out st' same.symm
    have b : m.2 = r.note := by
      unfold m markOn marked
      simp only [s9, reduceCtorEq, Nat.reduceEqDiff, false_and, if_false]
    have := M.kept z S s9 fit' g
    refine ⟨_, congrArg some (Prod.ext ?_ rfl), by rw [b, ← same]; exact this⟩
    rw [marked_fst, if_neg (by omega), ← same, S.own.2.1 s9]
    exact congrArg some (if_neg (by omega)).symm
  · obtain ⟨v, ev', g⟩ := value_of_spec ((D _ _ _).round x _ y X)
    rw [if_neg (show ¬ ((r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 ∨ (r.run.party i).stage = 9) by omega)] at g
    rw [if_neg nine, Linked.rounded_eq, ev']
    change Gives v (next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i)
      (Keygen.early (hashesAt C.toOutside T t.bare i) x (r.run.party i)) (bytes y.val)) _ at g
    generalize next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i) _ _ = v' at g same
    rcases v with ⟨x', reply⟩ | _ <;> rcases v' with _ | ⟨out, st'⟩ <;> try exact g.elim
    swap
    · exact ⟨_, congrArg some (Prod.ext (quiet same).symm rfl), stop same⟩
    obtain ⟨a, b⟩ := plain (by omega) (by omega) same g.1 g.2
    exact ⟨_, congrArg some (Prod.ext a rfl), b⟩

end Refine.Nunatak.Keygen.Bound
