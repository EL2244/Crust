import Block.Proof.Many.Looks
/-! # A forgery under key number `g` is a forgery in the game with one key -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Finset
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {w u : Cfg G Q} {r : Config (scheme Q)}

/-- The key of the holding was born in a session on key number `g`. -/
def BornAt (g : ℕ) (w : Cfg G Q) (h : Holding τ) : Prop := ∃ i ∈ h.com.parties, ∃ n sid,
  w.log.Started i n (.keygen h.com (.keygen sid)) ∧ w.log.Noted i n (.key h.key) ∧ Ours g w.shared.1 sid
theorem party {S : Scheme τ Oracle Oracle.Answer} (e : ∀ p i, S.card p i = i) {l : Log S} {c : ℕ} {P : ℕ → Prop} : l.Party c P ↔ P c :=
  ⟨fun ⟨_, a, p⟩ => (e _ _).symm.trans a ▸ p, fun p => ⟨c, e _ _, p⟩⟩
abbrev party₁ {l : Log (scheme Q)} {c P} := party (S := scheme Q) (fun _ _ => rfl) (l := l) (c := c) (P := P)
abbrev partyG {l : Log (many G Q)} {c P} := party (S := many G Q) (fun _ _ => rfl) (l := l) (c := c) (P := P)
variable (H : Tied bad g w u r)
include H
namespace Tied
theorem honest {h c} : (model Q).Honest r.log h c ↔ (capped _ Q).Honest w.log h c := by
  simp only [Model.Honest, party₁, partyG, H.rcorrupt, H.tidy.corrupt, model, capped, Model.static, false_and]
theorem enough {h} {P P' : ℕ → Prop} (p : ∀ c, P c → P' c) (e : (model Q).Enough r.log h P) : (capped _ Q).Enough w.log h P' :=
  le_trans e (card_le_card fun c a => by
    rw [@mem_filter _ _ (_)] at a ⊢; exact ⟨a.1, a.2.imp (p c) H.honest.not.1⟩)
theorem agreed {s h new} (a : (model Q).Agreed r.log s h new) : (capped _ Q).Agreed w.log s h new := by
  obtain ⟨aux, a⟩ := a
  have p (c) (b : r.log.Party c fun i => ∃ n, r.log.Started i n (.reshare h new aux)) :
      w.log.Party c fun i => ∃ n, w.log.Started i n (.reshare h new aux) := partyG.2 ((party₁.1 b).imp fun _ => H.rstarted _ _ _)
  cases s
  exacts [⟨aux, a.imp fun c b => ⟨b.1, p c b.2⟩⟩, ⟨aux, H.enough p a⟩]
theorem reach {s h₀ h} (a : (model Q).Reach r.log s h₀ h) : (capped _ Q).Reach w.log s h₀ h := by
  induction a with
  | first => exact .first
  | next _ a ih => exact .next ih (H.agreed a)
theorem line {s h₀ h} (a : (model Q).Line r.log s h₀ h) : (capped _ Q).Line w.log s h₀ h := by
  induction a with
  | first => exact .first
  | next _ a c p ih =>
    obtain ⟨n, aux, st, nt⟩ := party₁.1 p
    exact .next ih (H.agreed a) c (partyG.2 ⟨n, aux, H.rstarted _ _ _ st, H.rnoted _ _ _ nt⟩)
theorem protects {s h} (b : BornAt g w h) (p : (capped _ Q).Protects w.log s h) : (model Q).Protects r.log s h := by
  obtain ⟨i, mem, n, sid, st, nt, o⟩ := b
  have := (H.back i n _ sid st rfl (Ours.free o)).2 _ nt
  refine ⟨.inr ⟨i, mem, party₁.2 ⟨n, _, this⟩⟩, fun h' a => ?_⟩
  have := p.2 h' (H.reach a)
  simp only [Model.Fit, H.honest]; exact this
theorem released {y c q} (a : r.log.Released y c q) : w.log.Released y c q :=
  partyG.2 ((party₁.1 a).imp fun _ b => ⟨H.rstarted _ _ _ b.1, H.rnoted _ _ _ b.2⟩)
theorem signer {c q} (a : w.log.Answered c q) : c ∈ q.signers := by
  obtain ⟨y, a⟩ := a; obtain ⟨n, st, nt⟩ := partyG.1 a
  obtain ⟨c', st', -, b, -⟩ := H.tidy.noted _ _ _ nt
  obtain ⟨q', rfl, mem⟩ := b y rfl
  cases H.tidy.once _ _ _ _ st st'; exact mem
theorem new {did : ℕ → Request τ → Prop} {did'} (d : ∀ c q, did c q → did' c q) {f} (a : (capped _ Q).New w.log did' true 4 f) :
    (model Q).New r.log did true 4 f := fun h l ⟨q, a₁, a₂, a₃, _⟩ =>
  a h (H.line l) ⟨q, a₁, H.enough (fun c => d c q) a₂, fun c m b => d c q (a₃ c m (H.honest.2 b)), fun _ _ _ b => ⟨H.signer b, nofun⟩⟩
end Tied
omit H in
theorem Tidy.born (T : Tidy bad w) {h} (b : w.log.Born h) : ∃ g ∈ range G, BornAt g w h := by
  obtain ⟨i, mem, b⟩ := b.resolve_left id
  obtain ⟨n, aux, st, nt⟩ := partyG.1 b
  obtain ⟨c, st', d, -, k⟩ := T.noted _ _ _ nt
  cases T.once _ _ _ _ st st'
  cases aux with
  | keygen sid => have o := T.rooted sid (d sid rfl); exact ⟨_, mem_range.2 (T.lt o), i, mem, n, sid, st, nt, o⟩
  | _ => exact (k _ rfl rfl).elim
end Block.Many
