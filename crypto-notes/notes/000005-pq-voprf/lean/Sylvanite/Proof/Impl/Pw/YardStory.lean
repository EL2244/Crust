import Sylvanite.Proof.Math.Passwords.LimitDefs
import Sylvanite.Proof.Impl.Pw.YardPlays
import Sylvanite.Proof.Impl.Pw.WorksHarden
import Sylvanite.Spec.Code.Pw.YardStory
/-! The code tells the story as the specification does. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.YardStory
open Sylvanite.Pw HardenPlay YardPlay
open WebPlay (flaky ledger ShelfWf desk)
open AccountPlay (shelf nextV errandV renewalV visitV NextWf)
open HardenWorks (web web_is)

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I) {rate : quota.Rate}
  {rates : Array quota.Rate 2#usize} {tenant : Bytes} {keys : List (Key SK)} {t : ℕ × ℕ}

/-- The same next step and the same stores. -/
def Level (a : porter.Next St × Home) (b : Account.Next St × Yard.Home) : Prop :=
  nextV a.1 = .ok b.1 ∧ NextWf a.1 ∧ b.2 = a.2.view ∧ a.2.Wf

theorem act_agrees {now x p} {s : Home} (hn : now < 2 ^ 64) (hx : Runs H x p) (hs : s.Wf) :
    AgreesE H.ans Level (act rate now x s) (Yard.act (rateV rate) now p s.view) := fun h => by
  set d := Yard.holding (rateV rate) now s.ledger.val ⟨rateV rate, now, [], .works, .works, [], fun _ => none, [], false⟩
  have hd : WebPlay.okDesk d := by
    refine ⟨rate.burst.hBounds, rate.every_ms.hBounds, hn, fun y m => ?_⟩
    have := s.ledger.hBounds
    simp only [d, Yard.holding, charge] at m
    split_ifs at m <;> simp [Except.toOption, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Rate.charge, sat] at m <;> scalar_tac
  obtain ⟨⟨y, h', l', r'⟩, e, g, k, k'⟩ := WP.spec_imp_exists
    (hx (h, []) ⟨(d.ledger.map (·.map u64), []), rate, u64 now⟩ ⟨.works, .works, s.records, false⟩ hs)
  have z := desk_start hd s.records
  have er : (⟨u64 d.rate.burst, u64 d.rate.every⟩ : quota.Rate) = rate := by
    obtain ⟨a, b⟩ := rate
    exact congrArg₂ _ (UScalar.eq_of_val_eq (u64_val a.hBounds)) (UScalar.eq_of_val_eq (u64_val b.hBounds))
  rw [er] at z
  erw [z] at g
  refine ⟨((nextV y).mapError (·.getD .oprf)).map fun _ => (y, { s with ledger := l'.ledger.2.getLastD s.ledger, records := r'.records }),
    ((nextV y).mapError (·.getD .oprf)).map (·, Home.view { s with ledger := l'.ledger.2.getLastD s.ledger, records := r'.records }),
    h'.1, by simp only [act, ExceptT.run, ExceptT.mk]; erw [e]; simp only [Code.value_ok, Option.map_some], ?_, ?_⟩
  · show exec _ ((_ <$> p.run _) >>= _) h = _
    rw [bind_map_left, exec_bind]
    refine (congrArg (Option.bind · _) g).trans ?_
    have : (List.map (·.val) l'.ledger.2).getLastD s.ledger.val = (l'.ledger.2.getLastD s.ledger).val := List.getLastD_map ..
    cases nextV y <;> simp only [Option.bind_some, desk, Home.view, ← this] <;> rfl
  · cases c : nextV y
    exacts [rfl, ⟨c, k, rfl, k'⟩]

variable (ht : tenant.length < 2 ^ 20) (hk : (∀ x ∈ keys, x.1.length < 2 ^ 20) ∧ keys.length ≤ 2)
  (h₁ : t.1 < 2 ^ 64) (h₂ : t.2 < 2 ^ 64)
include ht hk h₁

theorem answer_agrees {m : Buf} (hm : long (bV m)) (s : Home) :
    AgreesE H.ans (fun a b => b.1 = bV a.1 ∧ b.2 = a.2.view ∧ a.2.records = s.records)
      (answer I rates tenant keys t m s) (Yard.answer H.shape (ratesV rates) tenant keys t (bV m) s.view) := by
  have := AgreesE.call fun h => serve_spec H mapCache mapTable_spec h (vecOf (keys.map named)).deref (fun _ => none) rates
    (str tenant) m.deref (u64 t.1) (s.quota, false) (mapCache_spec (by simp)) (by simpa [long, bV, bytesV] using hm)
  rw [deref_val, vecOf_val (by simp; omega), keysV_named fun x hx => lt32 (hk.1 x hx), sV_str (lt32 ht),
    show sV m.deref = bV m by simp, u64_val h₁] at this
  refine this.bind ?_
  rintro ⟨_ | o, _⟩ _ ⟨rfl, g⟩
  exacts [.throw _, .pure ⟨rfl, rfl, rfl⟩]

include h₂
theorem visit_agrees {x p} {s : Home} (hx : Runs H x p) (hs : s.Wf) : AgreesE H.ans Level
    (visit I rate rates tenant keys t x s) (Yard.visit H.shape (rateV rate) (ratesV rates) tenant keys t p s.view) := by
  refine (act_agrees H h₂ hx hs).bind ?_
  rintro ⟨⟨m, j⟩ | _ | (_ | _) | _, s⟩ ⟨_, _⟩ ⟨⟨⟩, w, rfl, g⟩
  · refine (answer_agrees H ht hk h₁ (by simpa [long, bV, bytesV] using w.2) s).bind ?_
    rintro ⟨y, s'⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩
    exact act_agrees H h₂ (fun h l z hz => AccountPlay.resume_spec H h l z j w.1 (.Ok y) hz) fun a => (e ▸ g a :)
  all_goals exact .throw _

omit ht hk h₁ h₂ [Hashing 𝒪]
section
variable {ans : ∀ q : Call K St SK, η → q.Ans × η} {s : Home}
theorem ran {c : Tale η Prop} {c' : Yard.Tale K St SK Prop} (h : AgreesE ans (fun a b => a.1 = b.1) (c s) (c' s.view)) :
    AgreesE ans Eq (c.run' s) (c'.run' s.view) := by
  simp only [StateT.run', map_eq_pure_bind]
  exact h.bind fun _ _ e => .pure e
theorem got {g : Home → Tale η Prop} {g' : Yard.Home → Yard.Tale K St SK Prop}
    (h : AgreesE ans (fun a b => a.1 = b.1) (g s s) (g' s.view s.view)) :
    AgreesE ans (fun a b => a.1 = b.1) ((get >>= g) s) ((get >>= g') s.view) := h
theorem next {c : Tale η (porter.Next St)} {c' : Yard.Tale K St SK (Account.Next St)} {g : _ → Tale η Prop} {g'}
    (h : AgreesE ans Level (c s) (c' s.view)) (k : ∀ a b s, nextV a = .ok b → NextWf a → Home.Wf s →
      AgreesE ans (fun a b => a.1 = b.1) (g a s) (g' b s.view)) :
    AgreesE ans (fun a b => a.1 = b.1) ((c >>= g) s) ((c' >>= g') s.view) :=
  h.bind (by rintro ⟨a, s⟩ ⟨b, _⟩ ⟨x, y, rfl, z⟩; exact k a b s x y z)
end

variable [Hashing 𝒪] (H : HostSpec I)
include ht in
theorem story_agrees {t : ℕ → ℕ × ℕ} (h : ∀ i ≤ 6, (t i).1 < 2 ^ 64 ∧ (t i).2 < 2 ^ 64) {account decoy pw pw'}
    {old new : Login.Both K SK} (hs : HardenPlay.short [account, decoy, pw, pw', old.kref, new.kref])
    (c₁ : old.stretch.ok) (c₂ : new.stretch.ok) {s : Home} (g : s.Wf) :
    AgreesE H.ans Eq (story I rate rates tenant t account decoy pw pw' old new s)
      (Yard.story H.shape (rateV rate) (ratesV rates) tenant t account decoy pw pw' old new s.view) := by
  obtain ⟨ha, hd, hp, hp', k₁, k₂⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [HardenPlay.short, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using hs
  have w₁ := web_is ht (k := (old.kref, old.pk)) (l := []) (by simpa) (by simp) c₁ hd
  have w₂ := web_is ht (k := (new.kref, new.pk)) (l := [(old.kref, old.pk)]) (by simpa using ⟨k₂, k₁⟩) (by simp) c₂ hd
  have w₃ := web_is ht (k := (new.kref, new.pk)) (l := []) (by simpa) (by simp) c₂ hd
  have x : (∀ x ∈ [(old.kref, old.sk)], x.1.length < 2 ^ 20) ∧ [(old.kref, old.sk)].length ≤ 2 := ⟨by simpa, by simp⟩
  have y : (∀ x ∈ [(new.kref, new.sk)], x.1.length < 2 ^ 20) ∧ [(new.kref, new.sk)].length ≤ 2 := ⟨by simpa, by simp⟩
  have z : (∀ x ∈ [(new.kref, new.sk), (old.kref, old.sk)], x.1.length < 2 ^ 20) ∧
    [(new.kref, new.sk), (old.kref, old.sk)].length ≤ 2 := ⟨by simpa using ⟨k₂, k₁⟩, by simp⟩
  have a i (hi : i ≤ 6 := by omega) := (h i hi).1
  have b i (hi : i ≤ 6 := by omega) := (h i hi).2
  have v₀ := visit_runs H (.Enrol (buf account) (buf pw))
  have v₁ := visit_runs H (.Check (buf account) (buf pw))
  have v₂ := visit_runs H (.Change (buf account) (buf pw) (buf pw'))
  have v₃ := visit_runs H (.Check (buf account) (buf pw'))
  simp only [visitV, bV_buf (lt32 ha), bV_buf (lt32 hp), bV_buf (lt32 hp')] at v₀ v₁ v₂ v₃
  have no (s : Home) : AgreesE H.ans (fun a b => a.1 = b.1) ((pure False : Tale η Prop) s)
    ((pure False : Yard.Tale K St SK Prop) s.view) := .pure rfl
  unfold story Yard.story
  refine ran ?_
  refine next (visit_agrees H ht x (a 0) (b 0) (v₀ _ _ w₁) g) ?_
  rintro (_ | _ | (k | _) | _) _ s₀ ⟨⟩ - g₀
  · exact no _
  · exact no _
  refine next (visit_agrees H ht x (a 1) (b 1) (v₁ _ _ w₁) g₀) ?_
  rintro (_ | _ | (k | _) | _) _ s₁ ⟨⟩ - g₁
  · exact no _
  · exact no _
  refine next (visit_agrees H ht z (a 2) (b 2) (v₁ _ _ w₂) g₁) ?_
  rintro (_ | n | (k | _) | _) _ s₂ ⟨⟩ wn g₂
  · exact no _
  swap
  · exact no _
  refine next (visit_agrees H ht z (a 3) (b 3) (renew_runs H wn _ _ w₂) g₂) ?_
  rintro (_ | _ | (k | _) | _) _ s₃ ⟨⟩ - g₃
  · exact no _
  · exact no _
  refine got ?_
  refine next (visit_agrees H ht y (a 4) (b 4) (v₂ _ _ w₃) g₃) ?_
  rintro (_ | n' | (k | _) | _) _ s₄ ⟨⟩ wn' g₄
  · exact no _
  swap
  · exact no _
  refine next (visit_agrees H ht y (a 5) (b 5) (renew_runs H wn' _ _ w₃) g₄) ?_
  rintro (_ | _ | (k | _) | _) _ s₅ ⟨⟩ - g₅
  · exact no _
  · exact no _
  refine next (visit_agrees H ht y (a 6) (b 6) (v₃ _ _ w₃) g₅) ?_
  rintro (_ | _ | (k | _) | _) _ s₆ ⟨⟩ - -
  · exact no _
  · exact no _
  exact got (.pure rfl)

end Sylvanite.Impl.Pw.YardStory
