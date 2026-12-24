import Refine.GyreHelpedBatch.Proof.Play.Hashed.KeysShim
/-! # A request uses the spots that it may use -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Guess
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α β : Type} {X : Option Inp} {ρ : Option (Run c.p)} {o : Spot c → Prop}

theorem Tame.serve_of {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} {no : Q → Bool}
    (hh : ∀ x s, no x = false → Tame o (h x s)) {p : Prog Q R α} (hp : p.Calls no 0) {P : α → Prop} (l : Leaves P p)
    {f : α × σ → Traced c β} (hf : ∀ y, P y.1 → Tame o (f y)) (s : σ) : Tame o (serveT h p s >>= f) := by
  have assoc {γ δ : Type} (m : Traced c γ) (g : γ → Traced c δ) (f : δ → Traced c β) : m >>= g >>= f = m >>= fun a => g a >>= f :=
    funext fun t => LawfulMonad.bind_assoc (m := Reads c) (m t) _ _
  induction p generalizing s with
  | ret a => exact hf (a, s) l
  | draw d k ih => rw [serveT, assoc]; exact (Tame.draw d).bind fun b => ih b (hp b) (l b) s
  | ask x k ih =>
    have e : no x = false := by have := hp.1; cases e : no x <;> simp_all
    rw [serveT, assoc]
    exact (hh x s e).bind fun r => ih r.1 (by simpa using hp.2 r.1) (l r.1) r.2
theorem lead_le {m n : ℕ} (h : m ≤ n) (v : Fin n → Fq) (w : Fin m → Fq) (s : Stream) : lead v s = lead v (lead w s) := by
  funext i; unfold lead; split_ifs <;> first | rfl | omega
theorem cut_le (z : Inp) : cut z ≤ 640 := by unfold cut; split_ifs <;> omega
abbrev T' (X : Option Inp) (ρ : Option (Run c.p)) (p : Traced c α) : Prop := Tame (Allows X ρ) p
theorem tame_dig {z} (h : ¬ Shaped c z ∨ X = some z) : T' X ρ (use (.dig z)) := .use h nofun
theorem tame_own {x} (h : barred X ρ (.inr x) = false) : T' X ρ (own x) := by
  rcases x with (z | z | z) | x
  · exact .use (not_not.1 (@of_decide_eq_false _ (_) h)) nofun
  · exact .use (not_not.1 (@of_decide_eq_false _ (_) h)) nofun
  · exact .back (not_not.1 (@of_decide_eq_false _ (_) h)) (fun s => congrArg (· <$> _) (funext fun v => lead_le le_rfl v _ s))
      fun _ => (Tame.use (s := .front z) True.intro nofun).map _
  · exact .use (not_not.1 (@of_decide_eq_false _ (_) h)) nofun
theorem tame_hidden {r : Option (Run c.p)} (h : ∀ x ∈ r, ρ = some x) (z) : T' X ρ (hidden r z) := by
  cases r
  · exact .draw _
  · exact .fresh (h _ rfl) nofun
theorem tame_frontAt (n z) : T' X ρ (frontAt n z) := by
  unfold frontAt
  split
  · exact (Tame.fresh (s := .front z) True.intro nofun).map _
  · exact .draw _
theorem tame_digAt {l : String} {p} (h : label l ∉ ["deal", "echo", "nonce", "hand-off", "mac", "pad", "draw", "signer-nonce"].map label) :
    T' X ρ (digAt (label l, p)) := (tame_dig (.inl (plain_label h))).map _
theorem tame_linkAt (n msg l) : T' X ρ (linkAt n msg l) := by
  induction l with
  | nil => exact tame_digAt (by decide)
  | cons x l ih => exact ih.bind fun _ => tame_digAt (by decide)
structure _root_.Refine.GyreHelpedBatch.Play.Hashed.Where.Fits (X : Option Inp) (ρ : Option (Run c.p)) (w : Where c) : Prop where
  coinIn : ∀ V t, T' X ρ (w.coinIn V t)
  lockIn : ∀ y, T' X ρ (w.lockIn y)
  labelIn : T' X ρ w.labelIn
  link : T' X ρ w.link
  rid : T' X ρ w.rid
  run : ∀ x ∈ w.run, ρ = some x
theorem Where.fits_none : (Where.none (c := c)).Fits X ρ := ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, .pure _, .pure _, nofun⟩
theorem _root_.Refine.GyreHelpedBatch.Play.Hashed.Where.Fits.raw {w : Where c} (h : w.Fits X ρ) (x) : T' X ρ (w.raw x) := by
  rcases x with ⟨y | y, t⟩ | y | ⟨lab, g, a, j⟩ | d | d | d
  · exact (h.coinIn _ _).bind fun _ => tame_frontAt _ _
  · exact .draw _
  · exact (h.lockIn _).bind fun _ => tame_frontAt _ _
  · refine h.labelIn.bind fun l => ?_
    cases l
    · exact .draw _
    · exact (tame_hidden h.run _).map _
  all_goals exact h.link.bind fun _ => .each fun _ => .each fun _ => .ite ((tame_hidden h.run _).map _) (.draw _)
variable (ω : Table c.p lock) (key : Keys c) (k : Notes c)
theorem tame_back {w : Where c} (h : w.Fits X ρ) (mv B) : T' X ρ (back ω w mv B) := by
  have plain {α : Type} (p : Act c.p lock W.Q W.R α) (T) : T' X ρ (serveT (cached w) p T) := Tame.serve (no := fun _ => false) (fun x T _ => by
    rcases x with y | x
    · exact y.elim
    · simp only [cached]
      split
      · exact .pure _
      · exact (h.raw x).map _) (Prog.Calls.none p 0) T
  cases mv with
  | join n ns =>
    refine (plain _ _).bind fun y => ?_
    split
    · exact h.rid.bind fun _ => (Tame.foldlM (fun _ _ => .ite (.pure _) ((tame_hidden h.run _).map _)) _ _).bind fun _ => .pure _
    · exact .pure _
  | round3 a j psi psi' =>
    simp only [back]
    split
    · exact h.link.bind fun _ => (tame_hidden h.run _).bind fun _ => (Tame.flag _).bind fun _ => (Tame.pure _).bind fun _ =>
        (plain _ _).bind fun _ => .pure _
    · exact (Tame.pure _).bind fun _ => (plain _ _).bind fun _ => .pure _
  | _ => exact (plain _ _).bind fun _ => .pure _
theorem fits_whereOf (q : Query c) : (whereOf key k q).Fits X (runOf k q) := by
  have n := Where.fits_none (c := c) (X := X) (ρ := runOf k q)
  unfold whereOf
  split
  · exact { n with lockIn := fun _ => .pure _, coinIn := fun _ _ => .pure _ }
  · split
    · rename_i e he
      refine { n with rid := tame_digAt (by decide), coinIn := fun _ _ => ?_, run := fun x hx => by cases hx; simp only [runOf, he, Option.map_some] }
      dsimp only
      split <;> first | exact (tame_digAt (by decide)).bind fun _ => .pure _ | exact (Tame.pure _).bind fun _ => .pure _ | exact .pure _
    · exact n
  · split
    · rename_i e _ he _
      exact { n with labelIn := (tame_dig (.inl (plain_label (by decide)))).map _, run := fun x hx => by cases hx; simp only [runOf, he, Option.map_some] }
    · exact n
  · split
    · exact { n with link := tame_linkAt .., run := fun x hx => by cases hx; rfl }
    · exact n
  · split
    · split
      · exact { n with link := tame_linkAt .., run := fun x hx => by cases hx; rfl }
      · exact n
    · exact n
  · split
    · split
      · exact { n with link := tame_linkAt .., lockIn := fun _ => (tame_linkAt ..).map _, run := fun x hx => by cases hx; rfl }
      · exact n
    · exact n
  · exact n
theorem tame_probe {r : Run c.p} (h : ρ = some r) (z v) : T' X ρ (probe r z v) := by
  have : probe r z v = fun t => (if Spot.hid r (.mac z) ∈ t.read then fun t => pure ((), { t with twice := True }) else
      (do let u : Fin 32 → Fin 256 ← use (.hid r (.mac z)); flag fun _ => ofFn u = v) : Traced c Unit) t := by
    funext t; unfold probe; split <;> rfl
  rw [this]
  exact Tame.dep _ fun _ => .ite (.set (fun t => { t with twice := True }) fun _ => ⟨rfl, rfl, fun _ => True.intro⟩)
    ((Tame.use (s := .hid r (.mac z)) h nofun).bind fun _ => .flag _)
theorem tame_probes (q : Query c) : T' X (runOf k q) (probes key k q) := by
  unfold probes
  split
  · split
    · rename_i e he
      refine .ite ?_ (.pure _)
      split
      · split
        · exact tame_probe (by simp only [runOf, he, Option.map_some]) ..
        · exact .pure _
      · exact .pure _
    · exact .pure _
  · split
    · refine .ite ?_ (.pure _)
      split
      · refine (tame_dig (.inl (plain_label (by decide)))).bind fun _ => (Tame.loop (fun a _ => ?_) _).bind fun _ => tame_probe rfl ..
        by_cases ha : a ∈ c.Ch
        · rw [decide_eq_false (not_not.2 ha)]
          exact (Tame.use (s := .mac _) (.inl fun s => (shaped_hand (.inr rfl) s).1 ha) nofun).map _
        · rw [decide_eq_true ha]
          exact (Tame.use (o := Allows X (some _)) (s := .hid _ (.mac _)) (Eq.refl _) nofun).map _
      · exact .pure _
    · exact .pure _
  · exact .pure _
theorem tame_serve {w : Where c} (h : w.Fits X ρ) (x B) (hx : barred X ρ x = false) : T' X ρ (serve ω w x B) := by
  rcases x with mv | x
  · exact tame_back ω h mv B
  · exact (tame_own hx).map _
theorem tame_streamAt (x B) : T' (some x) none (streamAt ω key k x B) := by
  have w : (whereOf key k (.inr (.val x))).Fits (some x) none := fits_whereOf key k (.inr (.val x))
  unfold streamAt
  extract_lets w'
  generalize some? _ = u
  rcases u with _ | y
  · refine Tame.serve_of (tame_serve ω w) (free_coinAt k x) (coinAt_cut k x) (fun y hy => ?_) B
    obtain ⟨⟨_ | v, k'⟩, B'⟩ := y
    · exact .back (.inr rfl) (fun s => congrArg (· <$> _) (funext fun f => by rw [← lead_le le_rfl]))
        fun _ => (Tame.use (s := .front x) True.intro nofun).map _
    · exact .back (.inr rfl) (fun s => by show pure _ = pure _; rw [← lead_le (hy rfl).le]) fun _ => .pure _
  · exact (tame_back ω w _ _).bind fun _ => .back (.inr rfl) (fun s => by show pure _ = pure _; rw [← lead_le (cut_le x)]) fun _ => .pure _
theorem tame_step (q : Query c) (st) : T' (inputOf q) (runOf st.1 q) (step ω key q st) := by
  refine (tame_probes ..).bind fun _ => Tame.bind ?_ fun _ => (Tame.note _).bind fun _ => (Tame.flag _).bind fun _ => .pure _
  rcases q with a | (x | x | x)
  · exact Tame.serve (tame_serve ω (fits_whereOf ..)) (free_shim key st.1 (.inl a) nofun) _
  · exact Tame.serve (tame_serve ω (fits_whereOf ..)) (free_shim key st.1 (.inr (.dig x)) nofun) _
  · exact Tame.serve (tame_serve ω (fits_whereOf ..)) (free_shim key st.1 (.inr (.mac x)) nofun) _
  · exact tame_streamAt ω key st.1 x st.2
end Refine.GyreHelpedBatch.Play.Hashed.Guess
