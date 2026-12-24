import Gyre.Party.Bridge.Proof.DeliverEnterTools
import Gyre.Party.Bridge.Proof.DeliverStartSign
/-! # A member enters a node -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Proofs)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Calm place opens tagsOn valid)
set_option linter.unusedSectionVars false
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {n : ℕ} {t : TProc p κ} {B : TBatch p κ}
variable {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {x x' : Member} {wl : Drawn.Wallet p} {t' : TProc p κ}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)}
/-- The world after the shade and the process have changed. -/
def World.ends (w : World p κ) (n : ℕ) (y : Shade p) (t : TProc p κ) (fs : List (Gyre.Keyed.Typed.Job × Digest × Digest × ℕ)) : World p κ :=
  { w with d := { w.d with shades := w.d.shades.set n y }, s := { w.s with procs := w.s.procs.set n t, first := fs } }
theorem effect_ends {y' ph st er lg fs} (hl : ∀ e ∈ x.log, e ∈ lg) (hv : ∀ r', ph = Phase.running r' → r'.vote ≠ .disclosed)
    (hf : fs = w.s.first ∨ ∃ sid V k, fs = (t.job, sid, V, k) :: w.s.first ∧ x.batch.sid = digestBytes sid ∧ (digestBytes V, k) ∈ lg ∧
      ¬ ∃ k', (t.job, sid, V, k') ∈ w.s.first) :
    Effect gt gp Ends n x { x with phase := ph, stated := st, earlier := er, log := lg } t w (w.ends n y' t' fs) :=
  ⟨⟨rfl, rfl, rfl, rfl, id, _, rfl⟩, ⟨rfl, rfl, rfl, rfl, _, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, hl⟩, hf, .inl ⟨rfl, rfl, rfl⟩,
    .inl ⟨rfl, fun r' e q => absurd q (hv r' e)⟩⟩
theorem Effect.put {w' : World p κ} {d₀} (h : Effect gt gp Ends n x x' t' { w.put n t' with s := { (w.put n t').s with disk := d₀ } } w')
    (e : t'.job = t.job ∧ t'.party = t.party ∧ t'.out = t.out ∧ t'.coins = t.coins := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    Effect gt gp Ends n x x' t { w with s := { w.s with disk := d₀ } } w' := by
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨s₁, s₂, s₃, s₄, t'', s₅⟩ := h.state
  exact ⟨h.desk, ⟨s₁, s₂, s₃, s₄, t'', s₅.trans (List.set_set ..)⟩, h.book, h.fixed, a ▸ h.first, b ▸ h.disk, c ▸ d ▸ h.opened⟩
theorem Ready.put (A : Ready gt gp z sign w n t B v c c₀ x wl D r y u l₀) {r'} (hr : r'.members = r.members ∧ r'.got = r.got ∧ r'.shown = r.shown ∧ r'.vote = r.vote) (hv : r'.view.length = 64)
    (ht : t'.party = t.party ∧ t'.job = t.job ∧ t'.key = t.key ∧ t'.task = t.task ∧ t'.s1 = t.s1 ∧ t'.nonce = t.nonce ∧ t'.spare = t.spare ∧
      t'.approved = t.approved ∧ t'.batch = t.batch ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.own = t.own ∧ t'.keys = t.keys ∧ t'.said = t.said := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) {u'}
    (hu : u'.D = u.D ∧ u'.shown = u.shown ∧ u'.vote = u.vote ∧ u'.stated = u.stated ∧ u'.earlier = u.earlier ∧ u'.text = u.text ∧
      u'.earlierText = u.earlierText := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    Ready gt gp z sign (w.put n t') n t' B v c c₀ x wl D r' y u' l₀ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, k₁, k₂, k₃, k₄, k₅⟩ := ht
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hr; obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := hu
  exact ⟨⟨A.ok, A.sizes, A.ground, A.record, A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ (h₈ ▸ A.base.approved),
    A.dealt.congr (by exact ⟨rfl, rfl, rfl⟩) ⟨h₁, h₂, h₉, k₁, k₂, k₃⟩, ⟨by rw [r₁, h₁]; exact A.holds.members, by rw [r₁, r₂, h₁, k₄]; exact A.holds.got⟩⟩,
    A.room, List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.proc).1, k₅ ▸ A.said, hv, A.past, A.apart, A.log,
    by rw [h₁, h₄]; exact A.who, A.same, A.batch, by rw [u₁, u₂, u₃, u₄, u₅, u₆, u₇, r₁, r₃, r₄]; exact A.pub⟩
theorem Ready.few (A : Ready gt gp z sign w n t B v c c₀ x wl D r y u l₀) : p.N < 256 := by have := A.ok.1; omega
theorem put_same (hp : w.s.procs[n]? = some t) : w.put n t = w := by
  simp only [World.put, Gyre.Keyed.Typed.set_same hp]
/-- A statement with its tags, made on both sides. -/
theorem gives_tagged (F : Facts) (A : Ready gt gp z sign w n t B v c c₀ x wl D r y u l₀) {u' : Pub p} {r' : Run} {w' : World p κ} (hb : w'.b = w.b) (hd : w'.d = w.d) (hs : w'.s.record = w.s.record)
    (hu : u'.D = r.members ∧ u'.view = r'.view) (hr : r'.members = r.members ∧ r'.got = r.got) {kind V a e} (hk : kind < 256)
    (hV : kind ≠ 7 → r'.view = digestBytes V) (he : e = gt (.hash (.statement kind B.sid (if kind = 7 then 0 else V) a)))
    {f : Bytes → Bytes → Tr p κ α} {o w''} (next : Gives gt gp z H E sign (f (digestBytes e) (x.vouch (ora κ gt gp c v x wl sign) r' kind (digestBytes a)).1) w' o w'') :
    x.statement (ora κ gt gp c v x wl sign) r' kind (digestBytes a) = digestBytes e ∧
    (seen κ gt gp).digest 17 (statementText y u' kind (digestBytes a)) = digestBytes e ∧
    Gives gt gp z H E sign (do let s ← statementT κ wd y u' kind (digestBytes a); let τ ← tagsT κ wd y u' s (evC gt z w.b (tagsOn t B.sid e)); f s τ) w' o w'' := by
  have e₁ := (A.dealt.statement (gp := gp) (v := v) (c := c) (sign := sign) A.few hk hV a).trans (congrArg _ he.symm)
  have e₂ : (seen κ gt gp).digest 17 (statementText y u' kind (digestBytes a)) = digestBytes e := by
    rw [← e₁, statementText, A.batch.1, hu.2]; rfl
  refine ⟨e₁, e₂, (Gives.dig _ _).bind ?_⟩
  rw [e₂]
  refine .bind (hb ▸ F.tags p κ gt gp z H E sign w' t B v c c₀ x wl r D y u' e
    ⟨A.ok, A.sizes, hb ▸ A.ground, by rw [hd, hs]; exact A.record, A.base, A.dealt, A.holds⟩ A.batch.1 A.who.2.1 hu.1) ?_
  simpa only [Member.vouch, e₁, hr.1, hr.2] using next
theorem length_text (A : Ready gt gp z sign w n t B v c c₀ x wl D r y u l₀) {u' : Pub p} (h : u'.view.length = 64) (kind) (a : Digest) : (statementText y u' kind (digestBytes a)).length = 193 := by
  rw [statementText, A.batch.1, A.dealt.sid]; split_ifs <;> simp [zeros, h]
end Gyre.Party.Bridge
