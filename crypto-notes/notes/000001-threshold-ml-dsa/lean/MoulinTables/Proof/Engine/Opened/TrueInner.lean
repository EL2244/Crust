import MoulinTables.Proof.Engine.Opened.TrueNormal
import MoulinTables.Proof.Engine.Opened.Quiet
import MoulinTables.Proof.Engine.Opened.Sim

/-! # One call of the engine on both sides -/
noncomputable section
namespace MoulinTables.Opened.Sides
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog Flat
open Setup.Setting (Serves Gate Look Draw naming)
open MoulinTables.Run.Local (onto isFix leaves_map leaves_seq leaves_bind bind_leaves leaves_via leaves_map' join_calls reply_calls verdict_calls fails_calls)
open Func (swap Uses Agree Kept Known)
open Sim (flat Within)
open Quiet (heavy heavyCall zero_bind zero_via zero_serve zero_forM)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}

section General
variable {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem via_still {h : (x : Q') → σ → PMF (R' x × σ)} {k : (x : Q) → Prog Q' R' (R x)} {v : (x : Q) → R x} {s : σ}
    (e : ∀ x, lawWith h (k x) s = .pure (v x, s)) (p : Prog Q R α) : lawWith h (p.via k) s = (fixed v p).map (·, s) := by
  induction p using Prog.induction_do with
  | hp a => rw [fixed_pure, PMF.pure_map]; rfl
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, ih, fixed_bind, fixed_sample, PMF.map_bind]
  | hc x k ih => simp only [via_bind, via_call, lawWith_seq, e, PMF.pure_bind, ih, fixed_bind, fixed_call]
theorem serve_onto {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {a : σ → σ} {J : σ → Prop} {o : Q → Bool}
    (e : ∀ c s, o c = false → J s → h c (a s) = (fun r => (r.1, a r.2)) <$> h c s ∧ Leaves (fun r => J r.2) (h c s))
    {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} (j : J s) :
    p.serve h (a s) = (fun r => (r.1, a r.2)) <$> p.serve h s ∧ Leaves (fun r => J r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨rfl, j⟩
  | draw l k ih => exact ⟨congrArg (Prog.draw l) (funext fun b => (ih b (hp b) j).1), fun b => (ih b (hp b) j).2⟩
  | ask x k ih =>
    have hx : o x = false := by simpa using hp.1
    have hk (r) : (k r).Calls o 0 := by simpa [hx] using hp.2 r
    obtain ⟨e₁, e₂⟩ := e x s hx j
    refine ⟨?_, leaves_bind e₂ fun r hr => (ih r.1 (hk _) hr).2⟩
    show h x (a s) >>= _ = _ <$> (h x s >>= _)
    rw [e₁, bind_map_left, map_bind]
    exact bind_leaves e₂ fun r hr => (ih r.1 (hk _) hr).1
theorem leaves_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {L : α → Prop} {p : Prog Q R α} (l : Leaves L p) (s : σ) :
    Leaves (fun r => L r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw _ k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact leaves_seq (h x s) fun b => ih b.1 (l b.1) b.2
theorem leaves_and {L L' : α → Prop} {p : Prog Q R α} (a : Leaves L p) (b : Leaves L' p) : Leaves (fun x => L x ∧ L' x) p := by
  induction p with
  | ret _ => exact ⟨a, b⟩
  | draw _ k ih => exact fun x => ih x (a x) (b x)
  | ask _ k ih => exact fun x => ih x (a x) (b x)
theorem fixed_leaves {L : α → Prop} {p : Prog Q R α} (l : Leaves L p) (v : (x : Q) → R x) : ∀ a ∈ (fixed v p).support, L a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact l
  | draw _ k ih => intro b hb; obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb; exact ih x (l x) b hx
  | ask x k ih => exact ih _ (l _)
theorem coupled_both {β β' : Type} {J : β → β' → Prop} (μ : PMF α) {f : α → β} {f' : α → β'} (h : ∀ a ∈ μ.support, J (f a) (f' a)) :
    Coupled J 1 0 (μ.map f) (μ.map f') :=
  Coupled.of_joint (μ.map fun a => (f a, f' a)) (PMF.map_comp ..) (PMF.map_comp ..) fun c hc => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; exact h a ha
end General

variable (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching) (τ : Y.Book) (γ : All Y P) (f : (c : Cell S P) → S.short.Ans c.label)
/-- The state of the first host. -/
abbrev Keys (S : Streaming Y) (P : Setup.Setting) := Option (P.Dg × (G.Sets → S.Key))
theorem hostR_func (c : G.Both) (s : G.Func) (k : Keys S P) :
    hostR X M τ γ f (.inl (.func c)) (s, k) = (funcAt X M γ c s).map fun r => (r.1, r.2, k) := by
  have one {β : Type} (x : Prog G.Hash (Hash.Ans G) β) : lawWith (fun c k => fixed (fun z => γ (.inl z)) (trueCode f τ c k))
      (x.via fun z => core (.hash z)) k = (fixed (fun z => γ (.inl z)) x).map (·, k) :=
    via_still (fun z => by simp only [core, lawWith_call, trueCode, fixed_map, fixed_call, PMF.pure_map]) x
  rcases c with c | c
  · cases c
    case draw i =>
      simp only [hostR, beside, under, office, funcAt, MoulinCores.Run.Enters.both, user]
      split_ifs
      · simp only [lawWith_map, core, lawWith_call, trueCode, fixed_map, fixed_sample, PMF.map_comp]; rfl
      · rw [fixed_pure, PMF.pure_map]; exact PMF.pure_map ..
    all_goals simp only [hostR, beside, under, office, one, PMF.map_comp]; rfl
  · simp only [hostR, beside, under, office, one, PMF.map_comp]; rfl
/-- The answers of `H'`. -/
def rawAt : (z : Y.Raw) → Y.Ans z
  | .inl x => γ (.inl (.name x))
  | .inr (.page κ p) => τ (κ, p)
  | .inr z => γ (.inr (.inr z))
theorem onward_at (z : Y.Raw) (s : G.Func) : lawWith (hostL X M γ) (Specified.onward τ z) s = .pure (rawAt τ γ z, s) := by
  rcases z with x | z
  · simp only [Specified.onward, lawWith_call, hostL, beside, funcAt, MoulinCores.Run.Enters.both, adversary, fixed_map, fixed_call, PMF.pure_map]; rfl
  · cases z <;> first | rfl | exact lawWith_call ..
theorem raw_at (z : Y.Raw) (s : G.Func × Keys S P) : lawWith (hostR X M τ γ f) (raw z) s = .pure (rawAt τ γ z, s) := by
  rcases z with x | z
  · simp only [raw, ask, lawWith_call]
    rw [hostR_func]
    simp only [funcAt, MoulinCores.Run.Enters.both, adversary, fixed_map, fixed_call, PMF.pure_map]; rfl
  · cases z
    case page κ p =>
      simp only [raw, ask, lawWith_call, hostR, beside, under, office, lawWith_map, core, trueCode, fixed_pure, PMF.pure_map]; rfl
    all_goals exact lawWith_call ..

/-- The call draws a salt. -/
def draws : G.Both → Bool | .inl (.draw _) => true | _ => false
theorem both_salt (c : G.Both) (h : heavy c = false) (h' : draws c = false) (s : G.Func) :
    Leaves (fun r => r.2.salt = s.salt) (MoulinCores.Run.Enters.both X M c s) := by
  rcases c with c | c
  · cases c <;> first | rfl | (simp [draws] at h'; done) | cases h
  · cases c
    case fix => cases h
    case hash => exact leaves_map _ fun _ => rfl
    case points | «show» => rfl
    case enter => simp only [MoulinCores.Run.Enters.both, adversary]; repeat' split
                  all_goals first | rfl | exact leaves_map _ fun _ => rfl
    case spoil => show (Prod.snd (_ : _ × G.Func)).salt = _; repeat' split
                  all_goals rfl
    all_goals show (Prod.snd ((_, _) : _ × G.Func)).salt = _; dsimp only; repeat' split
    all_goals rfl
/-- The two states of the functionality, after calls from the state `s₀`. -/
def Near (k : Option (Known G)) (s₀ : G.Func × Keys S P) (l : G.Func) (r : G.Func × Keys S P) : Prop :=
  l = swap k r.1 ∧ Agree k r.1 ∧ r.2 = s₀.2 ∧ Kept s₀.1 r.1 ∧ r.1.salt = s₀.1.salt
/-- The calls of the simulator on the left side. -/
def outward : (c : G.Both) → Acting Y (Both.Ans G c)
  | .inr (.hash z) => (Y.expand z).via (Specified.onward τ)
  | c => call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl c)
theorem inward_eq (c : G.Call) (s : G.Desk × G.Sim) : inward X I M τ c s =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c s.1).serve (front X M) s.2).via (outward τ) := rfl
theorem one_near {k s₀} (c : G.Both) (l : G.Func) (r : G.Func × Keys S P) (h : (heavy c || draws c) = false) (j : Near k s₀ l r) :
    Coupled (fun a b => a.1 = b.1 ∧ Near k s₀ a.2 b.2) 1 0 (lawWith (hostL X M γ) (outward τ c) l)
      (lawWith (hostR X M τ γ f) (Quiet.onward c) r) := by
  obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.1 h
  obtain ⟨a₁, a₂⟩ := Bool.or_eq_false_iff.1 h₁
  by_cases e : ∃ z, c = .inr (.hash z)
  · obtain ⟨z, rfl⟩ := e
    rw [outward, Quiet.onward, via_still fun z => onward_at X M τ γ z l, via_still fun z => raw_at X M τ γ f z r]
    exact coupled_both _ fun _ _ => ⟨rfl, j⟩
  · have e₁ : outward τ c = call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl c) := by
      rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd ⟨_, rfl⟩ e
    have e₂ : Quiet.onward c = ask (S := S) (P := P) (.func c) := by
      rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd ⟨_, rfl⟩ e
    obtain ⟨s, κ⟩ := r
    obtain ⟨rfl, b, c', d, e'⟩ := j
    rw [e₁, e₂, ask, lawWith_call, lawWith_call, hostR_func]
    show Coupled _ 1 0 (fixed _ (MoulinCores.Run.Enters.both X M c (swap k s))) _
    rw [Func.both_swap X M b c a₁, fixed_map]
    refine coupled_both _ fun r hr => ?_
    have := fixed_leaves (leaves_and (Func.both_kept s X M c a₁ a₂) (both_salt X M c h₁ h₂ s)) _ r hr
    exact ⟨rfl, rfl, b.kept this.1, c', d.trans this.1, this.2.trans e'⟩

/-- The call names streams, starts a run or draws a salt. -/
def special (c : G.Call) : Bool := heavyCall c || match c with | .draw _ => true | _ => false
theorem front_plain (c : G.Call) (s : G.Sim) (h : special c = false) : (front X M c s).Calls (fun c => heavy c || draws c) 0 := by
  have acts' {β : Type} {x : G.Acts β} (h : x.Calls isFix 0) : (acts x).Calls (fun c => heavy c || draws c) 0 :=
    zero_via h fun c e => Calls.call_zero (by cases c <;> first | rfl | cases e) 0
  cases c with
  | fix | start | draw => cases h
  | hash | store | result | peek => exact (Calls.call_zero rfl 0).map
  | join => exact zero_bind (Calls.call_zero rfl 0) fun _ => acts' (join_calls ..)
  | reply => exact zero_bind (Calls.call_zero rfl 0) fun _ => acts' (reply_calls ..)
  | verdict => exact acts' (verdict_calls ..)
  | aside =>
    refine acts' ?_
    simp only [Setting.simulator]
    split
    · exact Calls.ite trivial (fails_calls ..).map
    · trivial
theorem intake_plain (c : G.Call) (d : G.Desk) (h : special c = false) :
    (intake X I c d).Calls special 0 ∧ Leaves (fun r => r.2.count = d.count) (intake X I c d) := by
  have sent (i n a) : (d.sent i n a).count = d.count := by cases a <;> rfl
  cases c with
  | fix | start | draw => cases h
  | reply => exact ⟨zero_bind (zero_forM (fun _ => Calls.call_zero rfl 0) _) fun _ => (Calls.call_zero rfl 0).map,
      leaves_seq _ fun _ => leaves_map _ fun _ => sent ..⟩
  | join => exact ⟨(Calls.call_zero rfl 0).map, leaves_map _ fun _ => sent ..⟩
  | _ => exact ⟨(Calls.call_zero rfl 0).map, leaves_map _ fun _ => rfl⟩
variable {k k₀ : Option (G.Program → G.Table)} {W : G.Program × G.Dg → Prop}
theorem front_onto (hW : ∀ s : G.Sim, s.known = k₀ → ∀ y, W y → flat ((onto k s).table y.1) y.2 = flat (s.table y.1) y.2) (c : G.Call) (s : G.Sim)
    (h : special c = false) (j : s.known = k₀ ∧ Within W s) : front X M c (onto k s) = (fun r => (r.1, onto k r.2)) <$> front X M c s ∧
      Leaves (fun r => r.2.known = k₀ ∧ Within W r.2) (front X M c s) := by
  have fin {β : Type} {x : G.Acts (β × G.Sim)} (l : Leaves (fun r => r.2.known = s.known ∧ Within W r.2) x) :
      Leaves (fun r => r.2.known = k₀ ∧ Within W r.2) (acts x) := leaves_via (j.1 ▸ l) _
  cases c with
  | fix | start | draw => cases h
  | hash | store | result | peek => exact ⟨by simp only [front, Functor.map_map], leaves_map _ fun _ => j⟩
  | join => exact ⟨by simp only [front, Sim.join_onto X M j.2 (hW s j.1), acts, via_map, map_bind], leaves_seq _ fun _ => fin (Sim.join_leaves X M j.2 _)⟩
  | reply => exact ⟨by simp only [front, Sim.reply_onto X M j.2 (hW s j.1), acts, via_map, map_bind], leaves_seq _ fun _ => fin (Sim.reply_leaves X M j.2 _)⟩
  | verdict => exact ⟨by simp only [front, Sim.verdict_onto X M j.2 (hW s j.1), acts, via_map], fin (Sim.verdict_leaves X M j.2 _)⟩
  | aside => exact ⟨by simp only [front, Sim.aside_onto X M, acts, via_map], fin (Sim.aside_leaves X M j.2 _ _)⟩
/-- **A call that names nothing, starts nothing and draws no salt.** -/
theorem inner_near (hW : ∀ s : G.Sim, s.known = k₀ → ∀ y, W y → flat ((onto k s).table y.1) y.2 = flat (s.table y.1) y.2) (c : G.Call)
    (h : special c = false) (d : G.Desk) (s : G.Sim) (j : s.known = k₀ ∧ Within W s) {n l} {r : G.Func × Keys S P} (j' : Near n r l r) :
    Coupled (fun a b => a.1 = (b.1.1, b.1.2.1, onto k b.1.2.2) ∧ Near n r a.2 b.2 ∧ b.1.2.1.count = d.count ∧ b.1.2.2.known = k₀ ∧ Within W b.1.2.2) 1 0
      (lawWith (hostL X M γ) (inward X I M τ c (d, onto k s)) l) (lawWith (hostR X M τ γ f) (inner X I M c (d, s)) r) := by
  obtain ⟨q₁, q₂⟩ := intake_plain X I c d h
  obtain ⟨e₁, e₂⟩ := serve_onto (front_onto X M hW) q₁ j
  rw [inward_eq, Quiet.inner_eq, e₁, via_map, Functor.map_map, lawWith_map, lawWith_map, lawWith_via, lawWith_via]
  refine Coupled.map (((Flat.run (fun c l r => one_near X M τ γ f c l r) (zero_serve q₁ (front_plain X M) s) j') |> (Flat.leaves · (leaves_and (leaves_serve q₂ s) e₂))).mono ?_ le_rfl le_rfl)
  rintro a b ⟨⟨e, u⟩, v, w⟩
  exact ⟨by rw [e], u, v, w⟩

end MoulinTables.Opened.Sides
