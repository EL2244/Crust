import Common.Hops.Proof.On
import Graupel.Proof.CommitRun
import Graupel.Proof.Games.Base.Mean
open Common.Hop
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common
open Common (Game Layer)
open Common.Hop (Caller)
open scoped ENNReal
variable (S : Setup)

abbrev may (h : Handle S) (st : S.Stem) : Prop := S.kind st = h.1
abbrev Values : S.Stem → Type := fun _ => Value S
abbrev KCall := Keyed.Call Seed (may S)
abbrev KReply : KCall S → Type := Keyed.Call.Reply (N := Seed) (Values S) (may S)
abbrev KCell := Keyed.Cell Seed (Handle S) S.Stem
abbrev Wide : S.O ⊕ KCell S → Type := Two S.VO (Keyed.Cell.Ans (Values S))
def Wide.law : (z : S.O ⊕ KCell S) → PMF (Wide S z) := laws S.νO (Keyed.Cell.law fun _ => unif (Value S))
inductive Mark | new | sealed | opened
def toKeyed : Layer Unit (Call.Reply S) Bool Unit (KReply S) Bool where
  σ := Handle S → Mark
  Z := S.O
  V := S.VO
  ν := S.νO
  first _ := pure ((), fun _ => .new)
  host
    | .ora (.inl z), m => .ask (.inr z) fun v => .ret (v, m)
    | .ora (.inr c), m => .ask (.inl (.ask c.2 c.1)) fun v => .ret (v, m)
    | .lot h st v, m => match m h with
      | .new => if ok : S.kind st = h.1 then .ask (.inl (.eval h st ok)) fun y =>
          .ret (some (y.1, v.map (y.2 + ·)), update m h .sealed) else .ret (none, m)
      | _ => .ret (none, m)
    | .opens h, m => match m h with
      | .sealed => .ask (.inl (.show h)) fun seed => .ret (some seed, update m h .opened)
      | _ => .ret (none, m)
    | .test st c seed, m => .ask (.inl (.ask seed st)) fun y => .ret (passes c y, m)
  last b _ := pure b
variable {S} {τ : Type}
def joined (rd : τ → S.Stem → Seed → Prog _ (Wide S) (Value S)) (ev : Handle S → S.Stem → Prog _ (Wide S) (Value S))
    (sh : Handle S → τ → Prog _ (Wide S) (Seed × τ)) :
    (x : Call S) → (Handle S → Mark) × τ → Prog _ (Wide S) (x.Reply × (Handle S → Mark) × τ)
  | .ora (.inl z), s => (·, s) <$> call (Sum.inl z)
  | .ora (.inr c), s => (·, s) <$> rd s.2 c.1 c.2
  | .lot h st v, s => match s.1 h with
    | .new => if S.kind st = h.1 then (fun y => (some (y.1, v.map (y.2 + ·)), update s.1 h .sealed, s.2)) <$> ev h st
      else pure (none, s)
    | _ => pure (none, s)
  | .opens h, s => match s.1 h with
    | .sealed => (fun r => (some r.1, update s.1 h .opened, r.2)) <$> sh h s.2
    | _ => pure (none, s)
  | .test st c seed, s => (fun y => (passes c y, s)) <$> rd s.2 st seed
theorem chance_joined {rd ev sh} (t : τ) (H : (c : KCall S) → τ → Prog (KCell S) (Keyed.Cell.Ans (Values S)) (KReply S c × τ))
    (hr : ∀ n st t, second (H (.ask n st) t) = (·, t) <$> rd t st n) (he : ∀ h st ok t, second (H (.eval h st ok) t) = (·, t) <$> ev h st)
    (hs : ∀ h t, second (H (.show h) t) = sh h t) (B : Caller (Call.Reply S)) :
    (Hop.box (Keyed.Cell.law fun _ => unif (Value S)) t H fun _ => True).chance ((toKeyed S).run B) =
      (wins (Wide.law S) (joined rd ev sh) (fun b _ => b) (B ()) (fun _ => .new, t) fun _ => none).toReal := by
  have e : Law.nest (toKeyed S).host (under S.VO H) = joined rd ev sh := by
    funext x ⟨m, t⟩
    rcases x with (z | c) | ⟨h, st, p⟩ | h | ⟨st, c, n⟩
    · rfl
    · show _ <$> (second (H (.ask c.2 c.1) t) >>= fun r => pure ((r.1, m), r.2)) = _
      rw [hr, bind_map_left, _root_.map_bind]; rfl
    · simp only [Law.nest, toKeyed, joined]
      split
      · split_ifs with ok
        · show _ <$> (second (H (.eval h st ok) t) >>= _) = _
          rw [he, bind_map_left, _root_.map_bind]; rfl
        · rfl
      · rfl
    · simp only [Law.nest, toKeyed, joined]
      split
      · show _ <$> (second (H (.show h) t) >>= _) = _
        rw [hs, _root_.map_bind]; rfl
      · rfl
    · show _ <$> (second (H (.ask n st) t) >>= fun r => pure ((passes c r.1, m), r.2)) = _
      rw [hr, bind_map_left, _root_.map_bind]; rfl
  rw [Hop.box, comp_on, ← chance_wins, ← e]
  simp only [decide_true, Bool.and_true]
  rfl

def baseAt (st : S.Stem) (n : Seed) : Prog _ (Wide S) (Value S) := call (R := Wide S) (.inr (.base n st))
def nameOf (h : Handle S) : Prog _ (Wide S) Seed := call (R := Wide S) (.inr (.name h))
inductive Named : Kept → Mark → Option Seed → Prop
  | new : Named .new .new none
  | sealed (n) : Named (.sealed n) .sealed (some n)
  | opened (o) : Named .opened .opened o
structure Pairs (s : Handle S → Kept) (T : Tab (Ora.Ans S)) (t : (Handle S → Mark) × Unit) (T' : Tab (Wide S)) : Prop where
  other : ∀ z, T (.inl z) = T' (.inl z)
  base : ∀ st n, T (.inr (st, n)) = T' (.inr (.base n st))
  named : ∀ h, Named (s h) (t.1 h) (T' (.inr (.name h)))
theorem Pairs.read {s T t T'} (r : Pairs (S := S) s T t T') (st n v) :
    Pairs s (put T (.inr (st, n)) v) t (put T' (.inr (.base n st)) v) :=
  ⟨fun z => by simp [put_ne, r.other], fun st' n' => by
    by_cases e : (st', n') = (st, n)
    · cases e; rw [put_same, put_same]
    · rw [put_ne _ (by simpa using e), put_ne _ (by simpa [and_comm] using e), r.base], fun h => by
    rw [put_ne _ (by simp)]; exact r.named h⟩
theorem Pairs.mark {s T m T'} (r : Pairs (S := S) s T (m, ()) T') (h : Handle S) {k a} (n : Named k a (T' (.inr (.name h)))) :
    Pairs (update s h k) T (update m h a, ()) T' := ⟨r.other, r.base, fun h' => by
  by_cases e : h' = h
  · subst e; simpa using n
  · simpa [update_of_ne e] using r.named h'⟩
theorem real_le (B : Caller (Call.Reply S)) :
    (real S).chance B ≤ (Keyed.early (may S) fun _ => unif (Value S)).chance ((toKeyed S).run B) := by
  rw [real, chance_wins, Keyed.early, chance_joined (rd := fun _ => baseAt) (ev := fun h st => nameOf h >>= baseAt st)
    (sh := fun h u => (·, u) <$> nameOf h) () _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl]
  refine ENNReal.toReal_mono (wins_ne_top _ _ _) ?_
  refine wins_le Pairs (fun _ => False) (fun _ _ d => d.elim) (fun _ _ d => d.elim)
    (fun _ _ _ _ _ _ e => by exact e) ?_ _ _ _ _ _ ⟨fun _ => rfl, fun _ _ => rfl, fun _ => .new⟩
  rintro x s T ⟨m, ⟨⟩⟩ T' F F' r le - -
  rcases x with (z | ⟨st, n⟩) | ⟨h, st, p⟩ | h | ⟨st, c, n⟩
  · simp only [realHost, joined, after_map, after_call]
    exact peek_le _ (r.other z) (fun v => le _ _ _ _ _ r) fun _ v => le _ _ _ _ _ ⟨fun z' => by
      by_cases e : z' = z
      · subst e; rw [put_same, put_same]
      · rw [put_ne _ (by simpa using e), put_ne _ (by simpa using e), r.other], fun _ _ => by simp [put_ne, r.base],
      fun h => by rw [put_ne _ (by simp)]; exact r.named h⟩
  · simp only [realHost, joined, after_map, baseAt, after_call]
    exact peek_le _ (r.base st n) (fun v => le _ _ _ _ _ r) fun _ v => le _ _ _ _ _ (r.read st n v)
  · have a : Named (s h) (m h) _ := r.named h
    simp only [realHost, joined]
    generalize hs : s h = k, hm : m h = k', ho : T' (.inr (.name h)) = o at a
    cases a <;> try exact (after_pure ..).trans_le ((le _ _ _ _ _ r).trans (after_pure ..).ge)
    dsimp only
    split_ifs
    · simp only [after_map, after_bind, after_sample, baseAt, nameOf, after_call, after_pure, ho]
      refine avg_mono _ fun n => ?_
      have r' : Pairs (update s h (.sealed n)) T (update m h .sealed, ()) (put T' (.inr (.name h)) n) :=
        ⟨fun z => by simp [put_ne, r.other], fun _ _ => by simp [put_ne, r.base], fun h' => by
          by_cases e : h' = h
          · subst e; simpa [put_same] using Named.sealed n
          · simpa [update_of_ne e, put_ne, e] using r.named h'⟩
      exact peek_le _ (r'.base st n) (fun v => le _ _ _ _ _ r') fun _ v => le _ _ _ _ _ (r'.read st n v)
    · exact (after_pure ..).trans_le ((le _ _ _ _ _ r).trans (after_pure ..).ge)
  · have a : Named (s h) (m h) _ := r.named h
    simp only [realHost, joined]
    generalize hs : s h = k, hm : m h = k', ho : T' (.inr (.name h)) = o at a
    cases a <;> try exact (after_pure ..).trans_le ((le _ _ _ _ _ r).trans (after_pure ..).ge)
    simp only [after_map, nameOf, after_call, after_pure, ho]
    exact le _ _ _ _ _ (r.mark h (.opened _))
  · simp only [realHost, joined, after_map, baseAt, after_call]
    exact peek_le _ (r.base st n) (fun v => le _ _ _ _ _ r) fun _ v => le _ _ _ _ _ (r.read st n v)
end Graupel.Proof.Commit
