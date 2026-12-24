import Rime.Estimates.Repair.Proof.MoveLidBoxes
import Rime.Estimates.Repair.Proof.MoveLidLoad
import Rime.Estimates.Repair.Proof.MoveWrapBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still (install)
open Rime.Estimates.Repair.Still.Keygen (Cell Below answer₁ priv base)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}
abbrev Fix (T : Signer G) := (z : Ora T ⊕ Cell G) → Below T z
abbrev Wd (T : Signer G) := Still.State T × Tb G
variable (g : Fix T)
def hostL (x : Still.Call T) (t : Still.State T) : PMF (x.Reply × Still.State T) := fixed g (openHost x t)
def hostR (x : Still.Call T) (t : Still.State T) : PMF (x.Reply × Still.State T) := fixed g (answer₁ x t)
abbrev KL := mix (hostL g) (Spot.law (G := G))
abbrev KR := mix (hostR g) (Spot.law (G := G))
def seen (z : Ora T) : z.Ans := g (.inl z)
def kept (z : Ora T) : z.Ans := Hop.eval g (priv G.W.h z)
def loud : Still.Call T ⊕ Spot G → Bool
  | .inl (.ora _) | .inl (.spare _ (some _) _) => false
  | .inl (.spare _ none q) => decide (Honest q)
  | .inl _ => true
  | .inr z => boxy z
theorem quiet (t : Still.State T) (x : Still.Call T) (h : loud (.inl x) = false) :
    ∃ r, hostL g x t = .pure (r, t) ∧ hostR g x t = .pure (r, t) := by
  cases x with
  | ora z => exact ⟨_, rfl, rfl⟩
  | spare n o q =>
    refine ⟨t.spared True n o q, rfl, ?_⟩
    cases o with
    | some _ => rfl
    | none =>
      have : ¬ Honest q := by simpa [loud] using h
      show PMF.pure (t.spared (¬ Honest q) n none q, t) = _
      rw [eq_true this]
  | _ => cases h
theorem route_open (h : Home G) {z : Ora T} (e : moved z = false) : route h z = below (.ora z) := by
  rcases z with x | _ | _ | _ <;> try rfl
  cases x <;> first | rfl | cases e
theorem kept_open {z : Ora T} (e : moved z = false) : kept g z = seen g z := by
  rcases z with x | _ | _ | _ <;> try rfl
  cases x <;> first | rfl | cases e
section
variable {H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)} {t : Still.State T} {U : Tb G}
theorem val_bl (x : Still.Call T) (F : x.Reply → Wd T → ℝ≥0∞) :
    Hop.val (mix H Spot.law) F (below x) (t, U) = avg (H x t) fun r => F r.1 (r.2, U) := val_below x F t U
theorem side_old {z : Spot G} {v : z.Ans} (h : U z = some v) (F : z.Ans → Wd T → ℝ≥0∞) :
    Hop.val (mix H Spot.law) F (side z) (t, U) = F v (t, U) := val_old h F t
theorem side_new {z : Spot G} (h : U z = none) (F : z.Ans → Wd T → ℝ≥0∞) :
    Hop.val (mix H Spot.law) F (side z) (t, U) = avg z.law fun v => F v (t, update U z (some v)) := val_new h F t
end
theorem val_open {H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)} (ora : ∀ z t, H (.ora z) t = .pure (seen g z, t))
    (h : Home G) {p : X T α} (o : Open p) (F : α → Wd T → ℝ≥0∞) (t U) :
    Hop.val (mix H Spot.law) F (p.via (route h)) (t, U) = F (Hop.eval (seen g) p) (t, U) := by
  induction p with
  | ret a => exact val_ret ..
  | draw p k ih => exact o.elim
  | ask z k ih =>
    refine (val_bind _ F (route h z) _ _).trans ?_
    rw [route_open h o.1]
    refine (val_bl (.ora z) _).trans ?_
    rw [ora, avg_pure]; exact ih _ (o.2 _)
variable {g} {t : Still.State T} {U U' : Tb G} {d : ℝ≥0∞}
theorem calm_le {Rl : α → β → Prop} {p : Mid T α} {p' : Mid T β} (h : Keygen.Twin loud Rl p p') (same : ∀ z, boxy z = false → U z = U' z)
    {F : α → Wd T → ℝ≥0∞} {F' : β → Wd T → ℝ≥0∞} (le : ∀ a b X X', Rl a b → Calm boxy U U' X X' → F a (t, X) ≤ F' b (t, X') + d) :
    Hop.val (KL g) F p (t, U) ≤ Hop.val (KR g) F' p' (t, U') + d := twin_le (quiet g t) h same le
theorem below_le {x : Still.Call T} (n : ∀ a o q, x ≠ .spare a o q) {P : x.Reply × Still.State T → Prop} (l : Leaves P (Still.answer x t))
    {F F' : x.Reply → Wd T → ℝ≥0∞} (le : ∀ r, P r → F r.1 (r.2, U) ≤ F' r.1 (r.2, U') + d) :
    Hop.val (KL g) F (below x) (t, U) ≤ Hop.val (KR g) F' (below x) (t, U') + d := by
  rw [val_bl, val_bl, hostL, openHost_other n]
  exact avg_slack fun r hr => le r (leaves_fixed (leaves_via l _) g r hr)
abbrev re (s : Over G) (m : List Made) : Over G := { s with made := m }
theorem checked_le {s : Over G} {m} {r : RecoveryData G} {no : β} {f f' : Dig → Over G → Mid T (β × Over G)} {F F' : β × Over G → Wd T → ℝ≥0∞}
    (dead : ∀ r u, r.2.lost → F r u = 0) (stay : F (no, s) (t, U) ≤ F' (no, re s m) (t, U') + d)
    (go : ∀ p c, s.params = some p → Hop.eval (seen g) (check p r).run = some c → c.gid ∉ s.far → (∀ y ∈ s.near, y.1 = c.gid → y.2 = r.publicValues) →
      Hop.val (KL g) F (f c.gid { s with near := (c.gid, r.publicValues) :: s.near }) (t, U) ≤
      Hop.val (KR g) F' (f' c.gid (re { s with near := (c.gid, r.publicValues) :: s.near } m)) (t, U') + d) :
    Hop.val (KL g) F (checked 6 s r no f) (t, U) ≤ Hop.val (KR g) F' (checked 7 (re s m) r no f') (t, U') + d := by
  simp only [checked, val_bind]
  rcases e : s.params with _ | p
  · simpa only [Option.elim_none, val_pure] using stay
  simp only [Option.elim_some, text]
  rw [val_open g (fun _ _ => rfl) _ (open_check p r), val_open g (fun _ _ => rfl) _ (open_check p r)]
  rcases c : Hop.eval (seen g) (check p r).run with _ | c'
  · simpa only [val_pure] using stay
  simp only [Nat.reduceLeDiff, true_and]
  split_ifs with b
  · rw [val_pure, dead _ _ rfl]; exact zero_le
  · push Not at b
    simpa only [e] using go p c' e c b.1 b.2

def Adds (t t' : Still.State T) (n : ℕ) : Prop :=
  t'.description = t.description ∧ t'.vk = t.vk ∧ t'.away = t.away ∧ ∃ l, t'.signers = t.signers ++ l ∧ l.length = n
theorem adds_none {t t' : Still.State T} (a : t'.description = t.description) (b : t'.vk = t.vk) (c : t'.away = t.away)
    (e : t'.signers = t.signers) : Adds t t' 0 := ⟨a, b, c, [], by simp [e], rfl⟩
theorem adds_start (i) : Leaves (fun r => Adds t r.2 0) (Still.answer (.start i) t) := by
  simp only [Still.answer]
  repeat' first | exact adds_none rfl rfl rfl rfl | exact leaves_map _ fun _ => adds_none rfl rfl rfl rfl | split
theorem adds_step (i r) : Leaves (fun r => Adds t r.2 0) (Still.answer (.step i r) t) := by
  simp only [Still.answer]
  split
  · exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => adds_none rfl rfl rfl rfl
  · exact adds_none rfl rfl rfl rfl
theorem adds_request (n l x) : Leaves (fun r => Adds t r.2 0) (Still.answer (.request n l x) t) := by
  simp only [Still.answer]
  repeat' first | exact adds_none rfl rfl rfl rfl | exact leaves_map _ fun _ => adds_none rfl rfl rfl rfl | split
theorem adds_recover (i r) : Leaves (fun r => Adds t r.2 r.1.1.toNat) (Still.answer (.recover i r) t) := by
  simp only [Still.answer]
  split
  · split
    · exact leaves_bind (leaves_true _) fun o _ => leaves_map _ fun _ => ⟨rfl, rfl, rfl, o.toList, rfl, by cases o <;> rfl⟩
    · exact adds_none rfl rfl rfl rfl
  · exact adds_none rfl rfl rfl rfl
theorem away_state (i x) : Leaves (fun r => r.2 = if Honest i ∧ ∀ p ∈ t.description, x.root ≠ some (.inl p) then
    { t with away := (x.root.bind Sum.getLeft?).toList ++ t.away } else t) (Still.answer (.away i x) t) := by
  simp only [Still.answer]
  split
  · exact leaves_map _ fun _ => rfl
  · exact rfl
def adopted (g : Fix T) (t : Still.State T) (c : Group G) (r : RecoveryData G) (q : Party G) (l : List (Still.Offer G)) :
    (Bool × List Bool × List Key) × Still.State T :=
  if l.length ≤ G.n * G.width then
    let x := Hop.eval (kept g) (install q r.publicValues (l.filterMap (t.value c.gid)))
    ((x.1.isSome, x.2), { t with signers := t.signers ++ x.1.toList.map (c, ·) })
  else ((false, [], []), t)
theorem adopt_eq {p c r q} (hp : t.description = some p) (hq : Honest q) (hc : Hop.eval (seen g) (check p r).run = some c) (l) :
    hostR g (.adopt r q l) t = .pure (adopted g t c r q l) := by
  refine (Keygen.fixed_via g (r := priv G.W.h) (fun z => by unfold priv; split <;> exact noDraw_call _) _).trans ?_
  show fixed (kept g) _ = _
  simp only [Still.answer, hp, hq, true_and, adopted]
  split_ifs
  · rw [fixed_bind, fixed_eval _ (open_check p r).noDraw, (open_check p r).eval (γ' := seen g) fun _ => kept_open g, hc,
      PMF.pure_bind, fixed_map, fixed_eval _ (noDraw_install _ _ _), PMF.pure_map]
  · rfl
theorem val_adoptL {p c r q} (hp : t.description = some p) (hq : Honest q) (hc : Hop.eval (seen g) (check p r).run = some c) (l F) :
    Hop.val (KL g) F (below (.adopt r q l)) (t, U) = F (adopted g t c r q l).1 ((adopted g t c r q l).2, U) := by
  rw [val_bl, show hostL g (.adopt r q l) t = _ from adopt_eq hp hq hc l, avg_pure]
theorem val_adoptR {p c r q} (hp : t.description = some p) (hq : Honest q) (hc : Hop.eval (seen g) (check p r).run = some c) (l F) :
    Hop.val (KR g) F (below (.adopt r q l)) (t, U) = F (adopted g t c r q l).1 ((adopted g t c r q l).2, U) := by
  rw [val_bl, adopt_eq hp hq hc l, avg_pure]
theorem adds_adopted (c r q l) : Adds t (adopted g t c r q l).2 (adopted g t c r q l).1.1.toNat := by
  unfold adopted; split_ifs
  · exact ⟨rfl, rfl, rfl, _, rfl, by dsimp only; generalize Hop.eval (kept g) (install q r.publicValues _) = x; rcases x with ⟨_ | a, _⟩ <;> rfl⟩
  · exact adds_none rfl rfl rfl rfl

def sdOf (t : Still.State T) (n : ℕ) : PieceSet G → Key := (t.signers[n]?.map (·.2.seed)).getD 0
def Loads (g : Fix T) (t : Still.State T) (P : Public G) (gid : Dig) (q : Party G) (n : ℕ) : Prop := ∃ a, t.signers[n]? = some a ∧
  a.1.gid = gid ∧ a.2.i = q ∧ (Hop.eval (kept g) (install q P ((held q).map fun C => (C, a.2.seed C)))).1.isSome
theorem loads_adopted {c r q l} (h : (adopted g t c r q l).1.1 = true) :
    Loads g (adopted g t c r q l).2 r.publicValues c.gid q t.signers.length := by
  unfold adopted at h ⊢; split_ifs at h ⊢
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨i, again⟩ := install_again _ e
  exact ⟨(c, a), by simp [e], rfl, i, by rw [again]; rfl⟩
structure Link (g : Fix T) (s : Over G) (t : Still.State T) : Prop where
  (live : s.lost = false) (params : t.description = s.params) (vk : t.vk = s.vk) (away : ∀ p ∈ t.away, p ∈ s.away)
  (count : t.signers.length = s.count) (apart : ∀ y ∈ s.near, y.1 ∉ s.far)
  (lids : ∀ o ∈ s.lids, Honest o.q ∧ ∃ P, (o.gid, P) ∈ s.near ∧ Loads g t P o.gid o.q o.n)
variable {s s₁ : Over G} {t₁ : Still.State T} {m : List Made}
theorem Loads.grow {P gid q n l} (h : Loads g t P gid q n) (e : t₁.signers = t.signers ++ l) :
    Loads g t₁ P gid q n ∧ sdOf t₁ n = sdOf t n := by
  obtain ⟨a, h, r⟩ := h
  have : t₁.signers[n]? = some a := by rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  exact ⟨⟨a, this, r⟩, by simp only [sdOf, this, h]⟩
theorem Link.home (l : Link g s t) {o} (h : o ∈ s.lids) : ¬ Foreign G s.far o.gid (number o.q) := by
  obtain ⟨q, P, n, -⟩ := l.lids o h
  exact fun f => f.elim (l.apart _ n) fun f => f _ q rfl
theorem Link.grow (l : Link g s t) (b : Boxes (sdOf t) s.far s.lids s.made m U U') {X X' : Tb G} (c : Calm boxy U U' X X') {n}
    (e : t₁.signers = t.signers ++ n) (live : s₁.lost = false) (params : t₁.description = s₁.params) (vk : t₁.vk = s₁.vk)
    (away : ∀ p ∈ t₁.away, p ∈ s₁.away) (count : s₁.count = s.count + n.length) (apart : ∀ y ∈ s₁.near, y.1 ∉ s₁.far)
    (near : ∀ y ∈ s.near, y ∈ s₁.near) (far : ∀ y ∈ s.far, y ∈ s₁.far) (lids : s₁.lids = s.lids) (made : s₁.made = s.made) :
    Link g s₁ t₁ ∧ Boxes (sdOf t₁) s₁.far s₁.lids s₁.made m X X' := by
  refine ⟨⟨live, params, vk, away, by rw [e, count, List.length_append, l.count], apart, fun o h => ?_⟩, ?_⟩
  · obtain ⟨q, P, a, k⟩ := l.lids o (lids ▸ h)
    exact ⟨q, P, near _ a, (k.grow e).1⟩
  · rw [lids, made]
    exact b.congr c (fun o h => by obtain ⟨-, P, -, k⟩ := l.lids o h; exact (k.grow e).2) far (fun _ => Iff.rfl) fun _ => Iff.rfl
end Rime.Estimates.Repair.Moves.Lidded
