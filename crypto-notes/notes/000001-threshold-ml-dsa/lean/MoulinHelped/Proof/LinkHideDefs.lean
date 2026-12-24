import Shared.Games.Base.Mean
import MoulinMajority.Proof.LinkHideBase
import MoulinHelped.Proof.ByteApart
import MoulinHelped.Proof.LinkPlan
open Common Common.Hop MoulinMajority.Linking.Hide
noncomputable section
namespace MoulinHelped.Linking.Hide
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
  | .disclose n _ => some ((s.names.getD n (.inr [])).elim (fun c => call (Svc.show c)) pure)
  | .refused n (.inl x) => some (match h : x.input with
    | none => pure [] | some y => (·.refused (modulus x.2.1)) <$> gS (s.names.getD n (.inr [])) y.1 (input_ok h) y.2)
  | _ => none
def five : (x : Svc) → Lv x.Reply
  | .g w y => pub (.g w y)
  | .at c w y _ => nameOf 5 s c >>= fun b => pub (.g w (encode [b] ++ y))
  | .show c => nameOf 5 s c
def six : (x : Svc) → List (ℕ × Bytes) → Lv (x.Reply × List (ℕ × Bytes))
  | .g w y, l => (·, l) <$> match l.find? fun p => w ≠ label "audit" ∧ encode [p.2] <+: y with
    | some x => own (2, x.1, w, y.drop (encode [x.2]).length) | none => pub (.g w y)
  | .at c w y _, l => (·, l) <$> own (2, c, w, y)
  | .show c, l => (fun x => (x, l ++ [(c, x)])) <$> (l.lookup c).elim (fresh 64) pure
theorem encode_cons (b : Bytes) (y : List Bytes) : encode (b :: y) = encode [b] ++ encode y := by simp [encode_form]
theorem gS_five (e w ok y) : (gS e w ok y).via (five s) = gAt 5 s e w y := by
  cases e with
  | inl c => rw [gS, gAt, if_pos (by decide)]; simp only [Sum.elim_inl, via_call, five]; congr 1; funext b; rw [encode_cons b y]
  | inr b => rw [gS, gAt, if_pos (by decide)]; simp only [Sum.elim_inr, via_call, five, pure_bind]
theorem level_five {x : SecretCall G} {p} (h : op s x = some p) (hs : s.disclosed = []) : level k 5 s x = (·, s) <$> p.via (five s) := by
  cases x with
  | ask f => cases f <;> cases h; simp only [level, HiddenStore.answer, HiddenStore.ask, hs, List.find?_nil]; rfl
  | commitHash n key y => cases h; rw [Hop.via_map, gS_five, Functor.map_map]; rfl
  | draws n x =>
    cases h; simp only [level]; split
    · next e => simp only [e]; rfl
    · next y e => rw [Hop.via_map, gS_five, Functor.map_map]; simp only [e]; rfl
  | refused n x =>
    rcases x with x | _ <;> cases h
    simp only [level]; split
    · next e => simp only [e]; rfl
    · next y e => rw [Hop.via_map, gS_five, Functor.map_map]; simp only [e]; rfl
  | dither n y r => cases h; rw [Hop.via_map, via_each]; simp only [gS_five, Functor.map_map]; rfl
  | disclose n l =>
    cases h; simp only [level]; rw [if_pos (by decide)]
    cases s.names.getD n (.inr []) <;> simp only [Sum.elim_inl, Sum.elim_inr, via_call, five, Hop.via_pure]
  | _ => cases h
theorem gS_six (hf : s.fixed = []) (e w ok y) : (gS e w ok y).serve six s.disclosed = (·, s.disclosed) <$> gAt 6 s e w y := by
  rw [gAt, if_neg (by decide)]
  cases e with
  | inl c => simp only [HiddenStore.gAt, Sum.elim, HiddenStore.own, hf, List.lookup]; rfl
  | inr b =>
    simp only [HiddenStore.gAt, Sum.elim_inr, HiddenStore.ask, HiddenStore.own, hf, List.lookup, gS, serve_call, six]
    split <;> next e => simp only [e]; rfl
theorem serve_each {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Z V α} {h : (x : Q) → σ → Prog Z V (R x × σ)} {t : σ}
    (u : ∀ i, (f i).serve h t = (·, t) <$> f' i) : (each n f).serve h t = (·, t) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [each, serve_seq, u 0, bind_map_left, ih fun i => u i.succ, _root_.map_bind]
    rfl
theorem level_six {x : SecretCall G} {p} (h : op s x = some p) (hf : s.fixed = []) :
    level k 6 s x = (fun r => (r.1, { s with disclosed := r.2 })) <$> p.serve six s.disclosed := by
  cases x with
  | ask f =>
    cases f <;> cases h
    have o (x : Place) : s.own x = call (Cell.own x) := by simp only [HiddenStore.own, hf, List.lookup]
    simp only [level, HiddenStore.answer, HiddenStore.ask, o, serve_call, six]
    split <;> next e => simp only [e]; rfl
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
  | disclose n l =>
    cases h; simp only [level, HiddenStore.answer]; rw [if_neg (by decide)]
    cases s.names.getD n (.inr []) with
    | inr b => rfl
    | inl c => simp only [Sum.elim_inl, serve_call, six, List.flatMap_nil, List.append_nil]; cases s.disclosed.lookup c <;> rfl
  | _ => cases h
end MoulinHelped.Linking.Hide
