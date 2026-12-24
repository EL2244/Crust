import Flurry.Proof.BaseFrame
import Common.Basic
import Common.Oracle
import Common.MLDSA
import Common.Prog
import Common.Laws
/-! # Two codes whose parts keep a relation have steps that keep it -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
variable {g : (z : Z) → V z} {g' : (z : Z') → V' z} {c : Code G σ V} {c' : Code G τ V'}

/-! ## What the parties' calls leave on the left state -/
/-- note keeps P. -/
def Noted (c : Code G σ R) (P : σ → Prop) : Prop := ∀ y d s, P s → P (c.note y d s)
theorem Noted.and {c : Code G σ R} {P P' : σ → Prop} (h : Noted c P) (h' : Noted c P') : Noted c fun s => P s ∧ P' s :=
  fun y d s hs => ⟨h y d s hs.1, h' y d s hs.2⟩
/-- SH x v holds after a party's call of G at x gave v, SF y o after a call of H, and notes keep both. -/
structure Sees (g : (z : Z) → V z) (c : Code G σ V) (SH : (x : GIn G) → x.Ans → σ → Prop) (SF : Bytes → Out → σ → Prop) :
    Prop where
  newH : ∀ x s, ∀ v ∈ (Common.fixed g (c.g x s)).support, SH x v ((mark x v).elim s (c.note (.inl x) · s))
  newF : ∀ y s, ∀ o ∈ (Common.fixed g (c.h y s)).support, SF y o (c.note (.inr y) (head o) s)
  keepH : ∀ x v, Noted c (SH x v)
  keepF : ∀ y o, Noted c (SF y o)
theorem sees_true : Sees g c (fun _ _ _ => True) fun _ _ _ => True :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
/-- The plain choice: the value is in the support at the present state, and the call stands in the log. -/
theorem sees_log (log : σ → List ((GIn G ⊕ Bytes) × Dig)) (hl : ∀ y d s, log (c.note y d s) = (y, d) :: log s)
    (hh : ∀ x y d s, c.g x (c.note y d s) = c.g x s) (hf : ∀ x y d s, c.h x (c.note y d s) = c.h x s) :
    Sees g c (fun x v s => v ∈ (Common.fixed g (c.g x s)).support ∧ ∀ d ∈ mark x v, (.inl x, d) ∈ log s)
      fun y o s => o ∈ (Common.fixed g (c.h y s)).support ∧ (.inr y, head o) ∈ log s := by
  refine ⟨fun x s v hv => ?_, fun y s o ho => ⟨by rwa [hf], by simp [hl]⟩,
    fun x v y d s h => ⟨by rw [hh]; exact h.1, fun e he => by simp [hl, h.2 e he]⟩,
    fun x v y d s h => ⟨by rw [hf]; exact h.1, by simp [hl, h.2]⟩⟩
  cases hm : mark x v with
  | none => exact ⟨hv, fun _ h => by cases h⟩
  | some d => exact ⟨by simpa [hh] using hv, fun e he => by cases he; simp [hl]⟩
variable {SH : (x : GIn G) → x.Ans → σ → Prop} {SF : Bytes → Out → σ → Prop}
def SeenPads (SH : (x : GIn G) → x.Ans → σ → Prop) (S : Finset (Party G)) (st : Party G → Label G) (sd : Party G → Seed)
    (d : Party G → Dig) (pad : Party G → Cover) (s : σ) : Prop :=
  ∀ j, if j ∈ S then SH (.commit (st j) (sd j)) (d j, pad j) s else pad j = 0
def SeenMu (SF : Bytes → Out → σ → Prop) (pk msg mu : Bytes) (s : σ) : Prop :=
  ∃ o o', SF pk o s ∧ SF (take 64 o ++ msg) o' s ∧ mu = take 64 o'
theorem AReach.bind {Pre : σ → Prop} {Mid : Option α → σ → Prop} {Post : Option β → σ → Prop} {p : Act σ V α}
    {f : α → Act σ V β} (hp : AReach g Pre p Mid) (hf : ∀ a, AReach g (Mid (some a)) (f a) Post)
    (hn : ∀ s, Mid none s → Post none s) : AReach g Pre (p >>= f) Post := fun s hs r hr => by
  rw [act_run_bind, fx_bind] at hr
  obtain ⟨⟨_ | a, s'⟩, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact hn s' (hp s hs _ ha)
  · exact hf a s' (hp s hs _ ha) r hr
theorem AReach.need {Pre : σ → Prop} {Post : Option α → σ → Prop} (o : Option α) (h : ∀ s, Pre s → Post o s) :
    AReach g Pre (need o) Post := (ALeaves.need o h).reach
theorem AReach.conseq {Pre Pre' : σ → Prop} {Post Post' : Option α → σ → Prop} {p : Act σ V α} (h : AReach g Pre p Post)
    (i : ∀ s, Pre' s → Pre s) (j : ∀ a s, Post a s → Post' a s) : AReach g Pre' p Post' :=
  fun s hs r hr => j _ _ (h s (i s hs) r hr)
/-- p keeps what notes keep, and its value meets E, which notes keep. -/
def Tells (g : (z : Z) → V z) (c : Code G σ V) (p : Act σ V α) (E : α → σ → Prop) : Prop :=
  (∀ a, Noted c (E a)) ∧ ∀ P, Noted c P → AReach g P p fun r s => P s ∧ ∀ v ∈ r, E v s
theorem Sees.H (h : Sees g c SH SF) (x) : Tells g c (c.callG x) (SH x) := ⟨h.keepH x, fun P hP s hs r hr => by
  simp only [Code.callG, OptionT.run_mk, fx_map, PMF.support_map] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  exact ⟨by dsimp only; cases mark x v; exacts [hs, hP _ _ s hs], by rintro _ ⟨⟩; exact h.newH x s v hv⟩⟩
theorem Sees.fips (h : Sees g c SH SF) (y) : Tells g c (liftM (c.callH y)) (SF y) := ⟨h.keepF y, fun P hP s hs r hr => by
  simp only [lift_run, Code.callH, fx_map, PMF.map_comp, PMF.support_map] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  exact ⟨hP _ _ s hs, by rintro _ ⟨⟩; exact h.newF y s v hv⟩⟩
theorem Tells.each {n : ℕ} {f : Fin n → Act σ V α} {E : Fin n → α → σ → Prop} (h : ∀ i, Tells g c (f i) (E i)) :
    Tells g c (each n f) fun v s => ∀ i, E i (v i) s := by
  refine ⟨fun v y d s hs i => (h i).1 _ y d s (hs i), ?_⟩
  induction n with
  | zero => exact fun P _ => .need (some _) fun _ h => ⟨h, fun _ _ i => i.elim0⟩
  | succ n ih =>
    refine fun P hP => ((h 0).2 P hP).bind (fun a => ?_) fun _ h => ⟨h.1, fun _ h => by cases h⟩
    refine (AReach.bind (ih (fun i => h i.succ) _ (hP.and ((h 0).1 a))) (fun v => .need (some _) fun s h' => ⟨h'.1.1, ?_⟩)
      fun _ h => ⟨h.1.1, fun _ h => by cases h⟩).conseq (fun s hs => ⟨hs.1, hs.2 a rfl⟩) fun _ _ h => h
    rintro _ ⟨⟩ i
    exact Fin.cases h'.1.2 (fun j => h'.2 v rfl j) i
theorem Sees.pads (h : Sees g c SH SF) (S st sd d) : Tells g c (c.pads S st sd d) (SeenPads SH S st sd d) := by
  refine Tells.each (E := fun j v s => if j ∈ S then SH (.commit (st j) (sd j)) (d j, v) s else v = 0) fun j => ?_
  split_ifs
  · refine ⟨fun v => h.keepH _ _, fun P hP => ((h.H _).2 P hP).bind (fun o => ?_) fun _ h => ⟨h.1, fun _ h => by cases h⟩⟩
    by_cases e : o.1 = d j
    · intro s hs r hr
      simp only [act_run_bind, test_run, e, if_true, pure_bind, act_run_pure, fx_pure, PMF.mem_support_pure_iff] at hr
      subst hr; exact ⟨hs.1, by rintro _ ⟨⟩; rw [← e]; exact hs.2 o rfl⟩
    · intro s hs r hr
      simp only [act_run_bind, test_run, e, if_false, pure_bind, fx_pure, PMF.mem_support_pure_iff] at hr
      subst hr; exact ⟨hs.1, fun _ h => by cases h⟩
  · exact ⟨fun _ _ _ _ h => h, fun P _ => .need (some _) fun _ h => ⟨h, by rintro _ ⟨⟩; rfl⟩⟩

/-! ## The parts keep a relation -/
/-- A part of two codes: it leaves the history m0 on a refusal and e a on the value a. There the states meet S, unless
the left one is bad or the history fails I. -/
abbrev Hook (g : (z : Z) → V z) (g' : (z : Z') → V' z) (I : Mem G → Prop) (S : Mem G → σ → τ → Prop) (B : Mem G → σ → Prop)
    (Pre : σ → τ → Prop) (p : Act σ V α) (p' : Act τ V' α) (m0 : Mem G) (e : α → Mem G) : Prop :=
  ALe g g' Pre p p' (fun r => S (r.elim m0 e)) fun r s => B (r.elim m0 e) s ∨ ¬ I (r.elim m0 e)
structure Hooks (g : (z : Z) → V z) (g' : (z : Z') → V' z) (c : Code G σ V) (c' : Code G τ V') (rho : Rho) (A : Mat)
    (SH : (x : GIn G) → x.Ans → σ → Prop) (SF : Bytes → Out → σ → Prop) (I : Mem G → Prop) (S : Mem G → σ → τ → Prop)
    (B : Mem G → σ → Prop) (m : Mem G) : Prop where
  h : ∀ x s t, S m s t → Common.fixed g (c.g x s) = Common.fixed g' (c'.g x t)
  f : ∀ y s t, S m s t → Common.fixed g (c.h y s) = Common.fixed g' (c'.h y t)
  note : ∀ y d s t, S m s t → S m (c.note y d s) (c'.note y d t)
  name : ∀ i p s t, S m s t → S (m.afterName i p) s t
  vouch : ∀ κ k d s t, m.keys κ = some k → k.done = some d → k.made → k.checked → S m s t → S (m.afterVouch k d.1) s t
  taken : ∀ τ a ct k s t, m.tokens τ = some a → a.bound = some ct → m.keys a.key = some k → S m s t → S (m.taken τ) s t
  offer : ∀ grp i, i ∉ G.C → Hook g g' I S B (S m) (c.offer m grp i) (c'.offer m grp i) m fun out => m.afterOffer grp i out.1
  «open» : ∀ o e a sum kid, m.offers o = some a → OpenOk m a e → Hook g g' I S B (fun s t => S m s t ∧ SH (.key e) kid s)
    (c.open m o (newKey e a sum kid)) (c'.open m o (newKey e a sum kid)) m fun _ => m.afterOpen o (newKey e a sum kid)
  agree : ∀ κ k j, m.keys κ = some k → k.made →
    Hook g g' I S B (S m) (c.give m k j (.agree k.sum)) (c'.give m k j (.agree k.sum)) m fun _ => m.afterAgree k j
  check : ∀ κ k d tag, m.keys κ = some k → k.done = some d → k.made →
    Hook g g' I S B (S m) (c.checks m k tag) (c'.checks m k tag) m fun ok => if ∀ j, ok j then m.afterCheck κ k else m
  keep : ∀ κ k sp sum pad w, m.keys κ = some k → k.done = none → let r := byPlace k.D w; let pk := pkOf rho A k r pad
    Hook g g' I S B (fun s t => S m s t ∧ SeenPads SH k.D (.piece k.grp) sp k.ds pad s ∧ SH (.turn k.kid) w s)
      (c.keep m κ k (k.vouch pk) r sum) (c'.keep m κ k (k.vouch pk) r sum) m (m.afterFinish κ k pk)
  commit : ∀ κ k, m.keys κ = some k → Hook g g' I S B (S m) (c.commit m k) (c'.commit m k) m (m.afterCommit κ)
  reveal : ∀ κ τ k d a mu salt T L sum msg, m.keys κ = some k → k.done = some d → m.tokens τ = some a → RevealOk κ k a T L →
    let ct : Request G := ⟨k.kid, mu, salt, T, L, sum⟩
    Hook g g' I S B (fun s t => S m s t ∧ SeenMu SF d.1 msg mu s) (c.reveal m τ k a ct) (c'.reveal m τ k a ct) m
      fun _ => m.afterReveal κ τ k d.1 a msg ct
  answer : ∀ τ sd a ct k pad w out o β, m.tokens τ = some a → a.bound = some ct → m.keys a.key = some k →
    let r := byPlace ct.S w
    Hook g g' I S B (fun s t => S m s t ∧ SeenPads SH ct.S k.token sd ct.L pad s ∧ SH (.spin ct.kid ct.mu ct.salt ct.S ct.L) w s ∧
        SF (point A k.row ct r pad) out s ∧ SF (take 48 out) o s ∧ SH (.bind k.row.b ct (take 48 out)) β s)
      (c.answer m τ k a ct r (G.clip (sampleInBall o)) β) (c'.answer m τ k a ct r (G.clip (sampleInBall o)) β) (m.taken τ)
      fun _ => m.afterAnswer τ a.key k ct (sampleInBall o)
  enter : ∀ grp i r ds sum v w, i ∉ G.C → i ∈ r.D → G.T ≤ #r.D → let k := entered grp i r ds v
    Hook g g' I S B (fun s t => S m s t ∧ SH (.turn r.kid) w s) (c.enter m m.next k r (byPlace r.D w) sum v)
      (c'.enter m m.next k r (byPlace r.D w) sum v) m (m.afterEnter k)
  give : ∀ κ k j nu γ, m.keys κ = some k → k.checked → (∀ l, γ ≤ k.budget l) →
    Hook g g' I S B (S m) (c.give m k j (.gift nu γ)) (c'.give m k j (.gift nu γ)) m fun _ => m.afterGive κ k j nu γ
  take : ∀ κ k nu J γ tag, m.keys κ = some k → k.nu = some nu →
    Hook g g' I S B (S m) (c.takes m k nu J γ tag) (c'.takes m k nu J γ tag) m fun ok => m.afterTake κ k (roomAfter k γ ok)
end Flurry
