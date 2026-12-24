-- Counterpart under static corruption: `MoulinHelped.Proof.LinkHideDefs`.
import Shared.Games.Base.Mean
import MoulinMajority.Proof.LinkHideBase
import MoulinHelped.Adaptive.OnBytes.Proof.ByteApart
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlan
open Common Common.Hop MoulinMajority.Linking.Hide
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
variable {G : Setup} {Q Z Z' α β σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

def Only (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only ok (k b) | .ask x k => ok x ∧ ∀ r, Only ok (k r)
theorem Only.bind {ok : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Only ok p) (u : ∀ a, Only ok (f a)) : Only ok (p >>= f) := by
  show Only ok (p.bind f)
  induction p with
  | ret a => exact u a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {ok : Q → Prop} {p : Prog Q R α} (f : α → β) (h : Only ok p) : Only ok (f <$> p) := h.bind fun _ => trivial
theorem Only.each {ok : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only ok (f i)) : Only ok (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem coup_serve {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {ok : Q → Prop} {a : (x : Q) → σ → Prog Z V (R x × σ)}
    {b : (x : Q) → τ → Prog Z' V' (R x × τ)} (J : σ → Tab V → τ → Tab V' → Prop)
    (one : ∀ x s U t U', ok x → J s U t U' → Coup ν ν' (a x s) U (b x t) U' fun y U y' U' => y.1 = y'.1 ∧ J y.2 U y'.2 U')
    {p : Prog Q R α} (h : Only ok p) : ∀ s U t U', J s U t U' →
      Coup ν ν' (p.serve a s) U (p.serve b t) U' fun y U y' U' => y.1 = y'.1 ∧ J y.2 U y'.2 U' := by
  induction p with
  | ret a => exact fun _ _ _ _ j => .ret ⟨rfl, j⟩
  | draw q k ih => exact fun s U t U' j => .draw fun c => ih c (h c) s U t U' j
  | ask x k ih =>
    refine fun s U t U' j => (one x s U t U' h.1 j).bind ?_
    rintro ⟨y, s₁⟩ U₁ ⟨y', t₁⟩ U₁' ⟨rfl, j₁⟩
    exact ih y (h.2 y) s₁ U₁ t₁ U₁' j₁
theorem via_eq (a : (x : Q) → Prog Z V (R x)) (p : Prog Q R α) : p.via a = Prod.fst <$> p.serve (fun x u => (·, u) <$> a x) () := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show (a x >>= fun r => (k r).via a) = Prod.fst <$> (((·, ()) <$> a x) >>= fun r => (k r.1).serve _ r.2)
    simp only [_root_.map_bind, bind_map_left, ih]
theorem serve_via {Q' : Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (h : (y : Q') → σ → Prog Z V (R' y × σ))
    (p : Prog Q R α) (s : σ) : (p.via r).serve h s = p.serve (fun x s => (r x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))

inductive Svc | g (w y : Bytes) | «at» (c : ℕ) (w y : Bytes) (ok : w ≠ label "audit") | «show» (c : ℕ)
abbrev Svc.Reply : Svc → Type | g .. | «at» .. => Stream | «show» _ => Bytes
abbrev Sv := Prog Svc Svc.Reply
theorem label_ne {a b : String} (ha : a ∈ labels) (hb : b ∈ labels) (h : a ≠ b) : label a ≠ label b := fun e =>
  h (List.inj_on_of_nodup_map Byte.labels_apart ha hb e)
theorem input_ok {x : StreamId} {y} (h : x.input = some y) : label y.1 ≠ label "audit" := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> simp only [StreamId.input, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact label_ne (by simp [labels]) (by simp [labels]) (by simp)
theorem brief_ok (key : Bool) : label (if key then "key" else "seed") ≠ label "audit" := by
  cases key <;> exact label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem dither_ok : label "dither" ≠ label "audit" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem draw_ok : label "draw" ≠ label "audit" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
def gS (e : ℕ ⊕ Bytes) (w : String) (ok : label w ≠ label "audit") (y : List Bytes) : Sv Stream :=
  e.elim (fun c => call (Svc.at c (label w) (encode y) ok)) fun b => call (Svc.g (label w) (encode (b :: y)))
variable (k : Kit G) (s : HiddenStore G)
def op : (x : SecretCall G) → Option (Sv x.Reply)
  | .ask (.g w y) => some (call (Svc.g w y))
  | .commitHash n key y => some ((·.read 0 192) <$> gS (s.names.getD n (.inr [])) _ (brief_ok key) y)
  | .draws n x => some (match h : x.input with
    | none => pure 0 | some y => (fun u i => u.draw (modulus x.2.1) i) <$> gS (s.names.getD n (.inr [])) y.1 (input_ok h) y.2)
  | .dither n y r => some ((fun v => ditherOf r (nth v)) <$> each 8 fun j => gS (s.names.getD n (.inr [])) _ dither_ok (y ++ [le 2 j]))
  | .wide n => some (MoulinHelped.wideOf <$> each 4 fun j => gS (s.names.getD n (.inr [])) _ draw_ok [text "wide", le 2 j])
  | .disclose n _ => some ((s.names.getD n (.inr [])).elim (fun c => call (Svc.show c)) pure)
  | .refused n (.inl x) => some (match h : x.input with
    | none => pure [] | some y => (·.refused (modulus x.2.1)) <$> gS (s.names.getD n (.inr [])) y.1 (input_ok h) y.2)
  | _ => none
/-- The call of the source whose stream a call of G reads. -/
def srcAt (w y : Bytes) : Option (ℕ × Bytes) :=
  (s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y).map fun x => (x.2, y.drop (encode [x.1]).length)
def five : (x : Svc) → Lv x.Reply
  | .g w y => (srcAt s w y).elim (pub (.g w y)) fun n => cells (s.own (3, n.1, w, n.2))
  | .at c w y _ => nameOf 5 s c >>= fun b => pub (.g w (encode [b] ++ y))
  | .show c => nameOf 5 s c
def six : (x : Svc) → List (ℕ × Bytes) → Lv (x.Reply × List (ℕ × Bytes))
  | .g w y, l => (·, l) <$> (srcAt s w y).elim (match l.find? fun p => w ≠ label "audit" ∧ encode [p.2] <+: y with
    | some x => own (2, x.1, w, y.drop (encode [x.2]).length) | none => pub (.g w y)) fun n => cells (s.own (3, n.1, w, n.2))
  | .at c w y _, l => (·, l) <$> own (2, c, w, y)
  | .show c, l => (fun x => (x, l ++ [(c, x)])) <$> (l.lookup c).elim (fresh 64) pure
theorem encode_cons (b : Bytes) (y : List Bytes) : encode (b :: y) = encode [b] ++ encode y := by simp [encode_form]
theorem ask_five (hs : s.disclosed = []) (w y) : cells (s.ask (.g w y)) = five s (.g w y) := by
  simp only [HiddenStore.ask, five, srcAt, hs, List.find?_nil]
  cases s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y <;> rfl
theorem gS_five (hs : s.disclosed = []) (e w ok y) (src : label w ≠ label "source") : (gS e w ok y).via (five s) = gAt 5 s e w y := by
  have no (z) : srcAt s (label w) z = none := by simp [srcAt, src]
  cases e with
  | inl c =>
    rw [gS, gAt, if_pos (by decide)]; simp only [Sum.elim_inl, via_call, five]; congr 1; funext b
    rw [encode_cons b y]; show _ = cells _; rw [ask_five s hs, five, no]; rfl
  | inr b => rw [gS, gAt, if_pos (by decide)]; simp only [Sum.elim_inr, via_call, pure_bind]; exact (ask_five s hs ..).symm
theorem input_src {x : StreamId} {y} (h : x.input = some y) : label y.1 ≠ label "source" := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> simp only [StreamId.input, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact label_ne (by simp [labels]) (by simp [labels]) (by simp)
theorem brief_src (key : Bool) : label (if key then "key" else "seed") ≠ label "source" := by
  cases key <;> exact label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem dither_src : label "dither" ≠ label "source" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem draw_src : label "draw" ≠ label "source" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem level_five {x : SecretCall G} {p} (h : op s x = some p) (hs : s.disclosed = []) : level k 5 s x = (·, s) <$> p.via (five s) := by
  cases x with
  | ask f => cases f <;> cases h; simp only [level, askAt, ask_five s hs, via_call]
  | commitHash n key y => cases h; rw [Hop.via_map, gS_five s hs _ _ _ _ (brief_src key), Functor.map_map]; rfl
  | draws n x =>
    cases h; simp only [level]; split
    · next e => simp only [e]; rfl
    · next y e => rw [Hop.via_map, gS_five s hs _ _ _ _ (input_src e), Functor.map_map]; simp only [e]; rfl
  | refused n x =>
    rcases x with x | _ <;> cases h
    simp only [level]; split
    · next e => simp only [e]; rfl
    · next y e => rw [Hop.via_map, gS_five s hs _ _ _ _ (input_src e), Functor.map_map]; simp only [e]; rfl
  | dither n y r => cases h; rw [Hop.via_map, via_each]; simp only [gS_five s hs _ _ _ _ dither_src, Functor.map_map]; rfl
  | wide n => cases h; rw [Hop.via_map, via_each]; simp only [gS_five s hs _ _ _ _ draw_src, Functor.map_map]; rfl
  | disclose n l =>
    cases h; simp only [level]; rw [if_pos (by decide)]
    cases s.names.getD n (.inr []) <;> simp only [Sum.elim_inl, Sum.elim_inr, via_call, five, Hop.via_pure]
  | _ => cases h
/-- Nothing is stated under a name. -/
def Unnamed : Prop := ∀ x : Place, x.1 = 2 → s.fixed.lookup x = none
theorem ask_six (hf : Unnamed s) (w y) : six s (.g w y) s.disclosed = (·, s.disclosed) <$> cells (s.ask (.g w y)) := by
  have o (c a b) : s.own (2, c, a, b) = call (Cell.own (2, c, a, b)) := by simp only [HiddenStore.own, hf (2, c, a, b) rfl]
  simp only [HiddenStore.ask, six, srcAt, o]
  cases s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
  | some n => rfl
  | none => simp only [Option.map_none, Option.elim_none]; split <;> next e => simp only [e]; rfl
theorem gS_six (hf : Unnamed s) (e w ok y) : (gS e w ok y).serve (six s) s.disclosed = (·, s.disclosed) <$> gAt 6 s e w y := by
  rw [gAt, if_neg (by decide)]
  cases e with
  | inl c => simp only [HiddenStore.gAt, Sum.elim, HiddenStore.own, hf (2, c, label w, encode y) rfl]; rfl
  | inr b => simp only [HiddenStore.gAt, Sum.elim_inr, gS, serve_call, ask_six s hf]
theorem serve_each {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Z V α} {h : (x : Q) → σ → Prog Z V (R x × σ)} {t : σ}
    (u : ∀ i, (f i).serve h t = (·, t) <$> f' i) : (each n f).serve h t = (·, t) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [each, serve_seq, u 0, bind_map_left, ih fun i => u i.succ, _root_.map_bind]
    rfl
theorem level_six {x : SecretCall G} {p} (h : op s x = some p) (hf : Unnamed s) :
    level k 6 s x = (fun r => (r.1, { s with disclosed := r.2 })) <$> p.serve (six s) s.disclosed := by
  cases x with
  | ask f => cases f <;> cases h; simp only [level, askAt, serve_call, ask_six s hf, Functor.map_map]
  | commitHash n key y => cases h; rw [serve_map, gS_six s hf, Functor.map_map, Functor.map_map]; rfl
  | draws n x =>
    cases h; simp only [level]; split
    · next e => simp only [e]; rfl
    · next y e => rw [serve_map, gS_six s hf, Functor.map_map, Functor.map_map]; simp only [e]; rfl
  | refused n x =>
    rcases x with x | _ <;> cases h
    simp only [level]; split
    · next e => simp only [e]; rfl
    · next y e => rw [serve_map, gS_six s hf, Functor.map_map, Functor.map_map]; simp only [e]; rfl
  | dither n y r => cases h; rw [serve_map, serve_each fun j => gS_six s hf .., Functor.map_map, Functor.map_map]; rfl
  | wide n => cases h; rw [serve_map, serve_each fun j => gS_six s hf .., Functor.map_map, Functor.map_map]; rfl
  | disclose n l =>
    cases h; simp only [level, HiddenStore.answer]; rw [if_neg (by decide)]
    cases s.names.getD n (.inr []) with
    | inr b => rfl
    | inl c => simp only [Sum.elim_inl, serve_call, six, List.flatMap_nil, List.append_nil]; cases s.disclosed.lookup c <;> rfl
  | _ => cases h

/-! ## The fall, with the names read from the service -/
/-- The first bytes of the streams that give run keys, by pair key and input. -/
abbrev Heads := List ((ℕ × Bytes) × Bytes)
def opening (h : Party G) : HiddenStore G := { s with down := s.down ++ [h], shownKems := s.shownKems ++ s.falling h, pos := 2 ^ 25 }
def pairUp (s : HiddenStore G) (e : (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) : Prog Q R (HiddenStore G) :=
  if e.1.1 ∈ s.shownPairs.map (·.1) then pure s else s.showPair e <$> fresh 64
def bytesBy (D : List (ℕ × Bytes)) (e : ℕ ⊕ Bytes) : Bytes := e.elim (fun c => (D.lookup c).getD []) id
def sourceUp (D : List (ℕ × Bytes)) (s : HiddenStore G) (x : Source G × ℕ) : Prog Q R (HiddenStore G) :=
  (s.showSource x.2 x.1 · (x.1.items.flatMap (bytesBy D))) <$> fresh 64
def showOne (D : List (ℕ × Bytes)) (c : ℕ) : Sv (List (ℕ × Bytes)) := (fun x => D ++ [(c, x)]) <$> call (Svc.show c)
def headsOf (D : List (ℕ × Bytes)) (h : Party G) : Heads := (s.made.filter (·.1.1 ∈ s.falling h)).map fun x => (x.1, bytesBy D (.inl x.2))
def fallS (h : Party G) : Sv (Leak × HiddenStore G × Heads) := do
  let s₂ ← (s.edges.filter (·.1.1 ∈ s.falling h)).foldlM pairUp (opening s h)
  let D ← (s.naming h).foldlM showOne []
  let s₃ ← (s.unopened h).foldlM (sourceUp D) s₂
  pure (s₃.leak h ((ownedBy s.names s.namesOf h).map (bytesBy D)), s₃, headsOf s D h)
/-- Level 5 with the names of a fall read first. -/
def levelP : (x : SecretCall G) → Lv (x.Reply × HiddenStore G)
  | .fall h .. => (fun r => (r.1, r.2.1)) <$> (fallS s h).via (five s)
  | x => level k 5 s x
def lvlP : SecGame G := .on (laws Cell.law Names.law) (begin k) (noted k (levelP k)) fun b s => pure (Log.verdict b s)
def IsFall : SecretCall G → Prop | .fall .. => True | _ => False
theorem levelP_rest {x : SecretCall G} (h : ¬ IsFall x) : levelP k s x = level k 5 s x := by cases x <;> first | rfl | exact (h trivial).elim
theorem coup_foldlM {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {f : σ → α → Prog Z V σ} {f' : τ → α → Prog Z' V' τ}
    (J : List α → σ → Tab V → τ → Tab V' → Prop) (l : List α)
    (one : ∀ done a s U t U', a ∈ l → J done s U t U' → Coup ν ν' (f s a) U (f' t a) U' (J (done ++ [a]))) :
    ∀ done s U t U', J done s U t U' → Coup ν ν' (l.foldlM f s) U (l.foldlM f' t) U' (J (done ++ l)) := by
  induction l with
  | nil => intro done s U t U' j; rw [List.append_nil]; exact .ret j
  | cons a l ih =>
    intro done s U t U' j
    rw [List.foldlM_cons, List.foldlM_cons, List.append_cons]
    exact (one done a s U t U' List.mem_cons_self j).bind (ih (fun d b s U t U' m => one d b s U t U' (List.mem_cons_of_mem _ m)) _)
def isRun (x : Place) : Prop := x.1 = 1 ∧ x.2.2.1 = label "run"
/-- A read of a cell, where the stream of a run key starts with its head. -/
def lift (hs : Heads) : (z : Cell ⊕ Names) → Lv (Two Cell.Ans Names.Ans z)
  | .inl (.own x) => ((hs.lookup (x.2.1, x.2.2.2)).filter fun _ => isRun x).elim (own x) fun b => (headed · b) <$> own x
  | z => call z
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
