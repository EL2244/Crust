import Sylvanite.Proof.HeadlinePasswordsWorks
import Sylvanite.Proof.Impl.Pw.YardStory
import Sylvanite.Proof.Math.Passwords.YardStoryLin
/-! The story through the machine on the two suites, for the specification and the code. -/
namespace Sylvanite.Impl.Pw.YardStory
open Aeneas Aeneas.Std Final Sylvanite.Pw Headline ENNReal
variable {Leak : Type} (f : ℕ → Leak) (g : Given) (X : Impl.Pw.Setting)
  (hX : ∃ s : SuiteId, s.tagged ∧ g.Shipped s.rust.id ∧ X = g.on s)
  {c₁ c₂ : Stretch} (h₁ : c₁.ok) (h₂ : c₂.ok)
include hX h₁ h₂

/-- Ten units at the service and one in the ledger carry the whole story, for an account without a record. -/
theorem porter_carried {r rates tenant account t decoy pw pw'} {s : Yard.Home} (h₀ : List.length tenant < 256)
    (h : Start r rates t 6 (fun _ => s.ledger) s.quota 10) (e : s.records account = none)
    (hs : ∀ x ∈ [account, pw, pw'], x.length < 2 ^ 20) :
    Sylvanite.Pw.Works (X.S.mapLeak f) X.hard [c₁, c₂] (Sylvanite.Pw.ofTwo fun old new =>
      Yard.story X.shapes r rates tenant t account decoy pw pw' old new s) (1 / 2 ^ 66) := by
  obtain ⟨S, hS, sh, rfl⟩ := hX
  refine Works.top ?_ (pw_harden_works f g S hS sh h₁ h₂ (account := account) (decoy := decoy) (pw := pw) (pw' := pw') h₀
    (h.room (by omega)))
  rintro (_ | ⟨a, _ | ⟨b, _ | _⟩⟩)
  exacts [.pure id, .pure id, Yard.story_top (fun k _ h => let ⟨x, e, e'⟩ := Option.map_eq_some_iff.1 h; e' ▸ (g.on S).resp k x e) h e (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp)) _ a b, .pure id]

theorem porter_carried_code {rate rates tenant account t decoy pw pw'} {s : Home} (h₀ : List.length tenant < 256)
    (h : Start (rateV rate) (ratesV rates) t 6 (fun _ => s.view.ledger) s.view.quota 10) (e : s.records account = none)
    (w : s.Wf) (hs : ∀ x ∈ [account, decoy, pw, pw'], x.length < 2 ^ 20) :
    X.Works [c₁, c₂] (fun O => Impl.Pw.ofTwo fun old new =>
      @story (X.hs O).toHasher _ _ _ _ (X.host O) rate rates tenant t account decoy pw pw' old new s)
      (Sylvanite.Pw.ofTwo fun old new =>
        Yard.story X.shapes (rateV rate) (ratesV rates) tenant t account decoy pw pw' old new s.view) (1 / 2 ^ 66) := by
  refine X.works (two_linear _ (fun _ _ _ => Yard.story_nat ..) fun _ _ => Yard.story_calm ..) ?_
    (porter_carried _ g X hX h₁ h₂ h₀ h (by simp [Home.view, e]) fun x m => hs x (by simp at m ⊢; tauto))
  rintro O (_ | ⟨a, _ | ⟨b, _ | _⟩⟩) ⟨⟩ k
  refine @story_agrees O _ _ _ _ _ _ _ tenant (by omega) (X.hs O) (X.spec O) _ (fun i hi => ?_) _ _ _ _ _ _ ?_ h₁ h₂ _ w
  · have := h.server.s₁; have := h.client.s₁; have := (h.mono hi).1; have := (h.mono hi).2
    omega
  have := k a (by simp); have := k b (by simp)
  simp only [HardenPlay.short, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs ⊢
  omega

end Sylvanite.Impl.Pw.YardStory
