import Glaze.Game.Proof.Keys.NamesDefs
import MoulinUnaided.Proof.EngineWire.MidOps
/-! # Names: the ends of a step of the parties -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Tight Valid Responds Before)
open Glaze.Game (OnKeys.Ends OnKeys.Shaped)
variable {G : Setup} {F : Face G} {β γ : Type} {s : Crs G} {ρ : Rules G} {t : Moulin.Engine.Task G}

theorem leaves_bind {Q : Type} {R : Q → Type} {P : β → Prop} {E : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ} (h : Leaves P p)
    (hf : ∀ a, P a → Leaves E (f a)) : Leaves E (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
/-- Each end of the code meets the test. -/
def All (P : β → Prop) (p : Mid F β) : Prop := Leaves P (ofCoins p)
theorem All.bind {P : β → Prop} {E : γ → Prop} {p : Mid F β} {f : β → Mid F γ} (h : All P p) (hf : ∀ a, P a → All E (f a)) : All E (p >>= f) := by
  unfold All; rw [oc_bind]; exact leaves_bind h hf
theorem All.map {E : γ → Prop} {p : Mid F β} {f : β → γ} (h : All (fun a => E (f a)) p) : All E (f <$> p) := h.bind fun _ h => h
theorem All.mono {P E : β → Prop} {p : Mid F β} (h : All P p) (e : ∀ a, P a → E a) : All E p := by
  have := h.bind (f := pure) (E := E) e; rwa [bind_pure] at this
theorem all_any (p : Mid F β) : All (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih => exact ih
abbrev Next (G : Setup) := Option (Kept G) ⊕ Sent G × (Got G → PartyProg G (Option (Kept G)))
def AfterBefore (s : Crs G) (t : Moulin.Engine.Task G) (l : List (Body G)) : Next G → Prop
  | .inl a => a = none ∧ l ≠ []
  | .inr y => (y.1.echo ≠ some .three ∧ y.1.echo ≠ some .final ∧ ∀ g : Got G, Before s t (g.body :: l) (y.2 g)) ∨
      y.1.echo = some .three ∧ l ≠ [] ∧ ∀ g : Got G, Responds s t l (challenge g.coin.2.2) (y.2 g)
theorem all_before {l} {p : PartyProg G (Option (Kept G))} (h : Before s t l p) (b : Bool) : All (F := F) (AfterBefore s t l) (advance b p) := by
  induction h with
  | ret l h => exact ⟨rfl, h⟩
  | coin l n f _ _ ih => exact ih
  | draw l x f _ _ ih => exact ih
  | send l m f a b c _ => exact .inl ⟨a, b, c⟩
  | three l m f a b c => exact .inr ⟨a, b, c⟩
def AfterResponds (s : Crs G) (t : Moulin.Engine.Task G) (l : List (Body G)) (γ : O) : Next G → Prop
  | .inl a => a = none
  | .inr y => y.1.echo = none ∧ ∀ g : Got G, OnKeys.Ends (Tight s t l γ (fun j e => g.body.ring (.z (.rk j e))) (g.body.ring (.z .ck))) (y.2 g)
theorem all_responds {l γ} {p : PartyProg G (Option (Kept G))} (h : Responds s t l γ p) (b : Bool) :
    All (F := F) (AfterResponds s t l γ) (advance b p) := by
  induction h with
  | ret => exact rfl
  | coin n f _ ih => exact ih
  | draw x f _ ih => exact ih
  | send m f a c => exact ⟨a, c⟩
theorem all_ends {ok} {p : PartyProg G (Option (Kept G))} (h : OnKeys.Ends ok p) (b : Bool) :
    All (F := F) (fun y : Next G => ∃ a, y = .inl a ∧ (a.isSome → ok)) (advance b p) := by
  induction h with
  | ret a h => exact ⟨a, rfl, h⟩
  | coin n f _ ih => exact ih
  | draw x f _ ih => exact ih
/-- Run `a` goes on to `b` and says `m`, when its code comes to `y`. -/
def Went (a b : Moulin.Engine.Run G) (m : Option (Said G)) : Next G → Prop
  | .inr y => b.wait = some (y.1.echo, y.2) ∧ b.kept = a.kept ∧ m.map (·.echo) = some (y.1.echo.filter (a.party ∈ ·.senders a.dg.1))
  | .inl (some _) => b.wait = none ∧ m.map (·.echo) = some (some .final)
  | .inl none => b.wait = none ∧ b.kept = a.kept ∧ m = none
theorem all_settle {P : Next G → Prop} (l : List (Moulin.Engine.Run G)) (c : ℕ) (a : Moulin.Engine.Run G) {p : Steps G (Kept G)} (hp : ∀ b, All (F := F) P (advance b p.run))
    (f : Seen G × Moulin.Engine.World G → Moulin.Engine.Party G → Moulin.Engine.Dealt) : All (F := F) (fun r => ∃ b y, P y ∧ r.2.runs = l.set c b ∧ b.party = a.party ∧ b.dg = a.dg ∧
      Went a b (r.1.map fun m => ⟨m.1, r.2.tags.head?.map (·.echo), f r⟩) y) (World.settle (real ρ s) ⟨l, [], [], []⟩ c a p) := by
  refine (hp _).bind ?_
  rintro ((_ | kept) | ⟨m, k⟩) h
  · exact ⟨_, _, h, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show All _ (pure _)
    rw [if_neg (show ¬ (real (F := F) ρ s).stops a kept from id)]
    exact ⟨_, _, h, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨_, _, h, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    rcases m.echo.filter _ with _ | e <;> rfl
variable {h : Parties G}
theorem all_look : All (F := F) (· = (h.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), h)) (parties ρ s .look h) := rfl
theorem all_base (x) : All (F := F) (·.2 = h) (parties ρ s (.base x) h) := .map ((all_any _).mono fun _ _ => rfl)
theorem all_pass (c v) : All (F := F) (fun r => r.2.runs = h.runs ∧ (r.1 = none ∧ r.2.passed = h.passed ∨ r.1.isSome ∧ r.2.passed = c :: h.passed ∧
    c ∉ h.passed ∧ ∃ a, h.runs[c]? = some a ∧ a.Leads ∧ a.kept.isSome)) (parties ρ s (.pass c v) h) := by
  simp only [parties]
  split
  · next a e =>
    split_ifs with k
    · refine .map ((all_any _).mono fun r _ => ?_)
      cases r
      exacts [⟨rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, .inr ⟨rfl, rfl, k.2.2, a, e, k.1, k.2.1⟩⟩]
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
theorem all_start (hS : OnKeys.Shaped) (hρ : ρ.Ok) (j W) (ht : t.to = none) : All (F := F) (fun r => r.2.passed = h.passed ∧ (r.1 = none ∧ r.2.runs = h.runs ∨
    r.1.isSome ∧ t.Ok ∧ j ∈ t.old ∧ h.runs.length < ρ.nb ∧ ∃ b e k, r.2.runs = h.runs ++ [b] ∧ b.party = j ∧ b.dg = (t, []) ∧ b.kept = none ∧
      b.wait = some (e, k) ∧ e ≠ some .three ∧ e ≠ some .final ∧ ∀ g : Got G, Before s t [g.body] (k g).run)) (parties ρ s (.start j t W) h) := by
  refine .map ?_
  simp only [answer, true_and]
  refine iteInduction (motive := All _) (fun k => ?_) fun _ => .inl ⟨rfl, rfl⟩
  have old : j ∈ t.old := by simpa [Moulin.Engine.Task.new, ht] using (mem_sdiff.1 k.2.1).1
  refine (all_any _).bind ?_
  rintro (x | _) -
  swap; · exact .inl ⟨rfl, rfl⟩
  dsimp only [real]
  rw [if_pos old, ite_self]
  refine (all_settle (P := AfterBefore s t []) _ _ _ (fun b => all_before (hS G ρ s W t j x hρ k.1 ht) b) fun _ => 0).mono ?_
  rintro r ⟨b, (a | y), hy, e, pa, dg, w⟩
  · exact absurd rfl hy.2
  obtain ⟨h1, h2, h3⟩ := hy.resolve_right fun c => c.2.1 rfl
  refine .inr ⟨?_, k.1, old, k.2.2.1, b, _, _, by simpa using e, pa, dg, w.2.1, w.1, h1, h2, h3⟩
  have := w.2.2
  rcases r with ⟨_ | _, _⟩
  · cases this
  · rfl
/-- The coin that a run gets with a reply. -/
def coinOf (a : Moulin.Engine.Run G) (e : Option Echo) (v : Coins G × Coin) : Coins G :=
  if a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0)
theorem all_step (c r held v y) (P : Next G → Prop) (hP : ∀ a e k, h.runs[c]? = some a → a.wait = some (e, k) → ∀ g : Got G, g.body = r.body →
      g.coin = coinOf a e v → ∀ b, All (F := F) P (advance b (k g).run)) :
    All (F := F) (fun o => o.2.passed = h.passed ∧ (o.1 = none ∧ o.2.runs = h.runs ∧ (∀ a ∈ h.runs[c]?, a.wait = none) ∨
      ∃ a b y, h.runs[c]? = some a ∧ a.wait.isSome ∧ P y ∧ o.2.runs = h.runs.set c b ∧ b.party = a.party ∧ b.dg = (a.dg.1, r :: a.dg.2) ∧
        Went a b o.1 y)) (parties ρ s (.step c r held v y) h) := by
  simp only [parties]
  split
  · next a e =>
    split
    · next n k w =>
      refine .map ((all_settle _ _ _ (hP a n k e w _ rfl rfl) fun r j => r.2.tags.head?.elim 0 (·.dealing (some j))).mono ?_)
      rintro o ⟨b, y, hy, e', pa, dg, went⟩
      refine ⟨rfl, .inr ⟨a, b, y, e, by simp [w], hy, e', pa, dg, ?_⟩⟩
      rcases y with (_ | _) | _ <;> exact went
    · next w =>
      refine ⟨rfl, .inl ⟨rfl, rfl, fun a' e' => ?_⟩⟩
      cases e.symm.trans e'
      rcases c : a.wait with _ | ⟨n, k⟩
      exacts [rfl, absurd c (w n k)]
  · next e => exact ⟨rfl, .inl ⟨rfl, rfl, fun a e' => absurd e' (e a)⟩⟩

end MoulinUnaided.EngineWire.PoolNames
