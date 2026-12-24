import Gyre.Party.Many.Proof.DeliverEnterTools
import Gyre.Party.Many.Proof.DeliverStartSign
/-! # A member enters a node: the worlds after a step -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c : Committee} {sl : ℕ} {x x' : Member} {wl : Wallet p} {t' : TProc p κ K}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)}
/-- The world after the shade and the process have changed. -/
def World.ends (w : World p κ K) (n : ℕ) (y : Shade p) (t : TProc p κ K) (fs : List Records.Typed.Mark) : World p κ K :=
  { w with d := { w.d with shades := w.d.shades.set n y }, s := { w.s with procs := w.s.procs.set n t, first := fs } }
theorem effect_ends {y' ph st er lg fs} (hl : ∀ e ∈ x.log, e ∈ lg) (hv : ∀ r', ph = Phase.running r' → r'.vote ≠ .disclosed)
    (hf : fs = w.s.first ∨ ∃ sid V k, fs = ⟨t.duty.job, sid, V, k, t.duty.root, Breaks t.duty⟩ :: w.s.first ∧ x.batch.sid = digestBytes sid ∧
      (if x.task.kind = .reshare then k = 0 ∧ gifted { x with phase := ph } ≠ [] else (digestBytes V, k) ∈ lg) ∧ ¬ ∃ m ∈ w.s.first, m.job = t.duty.job ∧ m.sid = sid ∧ m.V = V)
    (hd : t'.duty = t.duty := by rfl) :
    Effect gt gp Ends n x { x with phase := ph, stated := st, earlier := er, log := lg } t w (w.ends n y' t' fs) :=
  ⟨⟨rfl, rfl, rfl, id, _, rfl⟩, ⟨rfl, rfl, _, rfl, hd⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, hl⟩, hf, .inl ⟨rfl, rfl, rfl⟩,
    .inl ⟨rfl, fun r' e q => absurd q (hv r' e)⟩⟩
theorem Effect.put {w' : World p κ K} {d₀} (h : Effect gt gp Ends n x x' t' { w.put n t' with s := { (w.put n t').s with disk := d₀ } } w')
    (e : t'.duty = t.duty ∧ t'.party = t.party ∧ t'.out = t.out ∧ t'.coins = t.coins := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    Effect gt gp Ends n x x' t { w with s := { w.s with disk := d₀ } } w' := by
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨s₁, s₂, t'', s₅, s₆⟩ := h.state
  refine ⟨h.desk, ⟨s₁, s₂, t'', s₅.trans (List.set_set ..), s₆.trans a⟩, h.book, h.fixed, a ▸ h.first, ?_, ?_⟩
  · simpa only [stock, Records.Typed.Proc.com, a, b, World.put] using h.disk
  · simpa only [Records.Typed.Proc.com, a, c, d, World.put] using h.opened
theorem Ready.put (A : Ready gt gp z sign w n t B v c sl x wl D r y u l₀) {r'} (hr : r'.members = r.members ∧ r'.got = r.got ∧ r'.shown = r.shown ∧ r'.vote = r.vote) (hv : r'.view.length = 64)
    (ht : t'.party = t.party ∧ t'.duty = t.duty ∧ t'.slot = t.slot ∧ t'.s1 = t.s1 ∧ t'.nonce = t.nonce ∧ t'.spare = t.spare ∧
      t'.approved = t.approved ∧ t'.batch = t.batch ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.own = t.own ∧ t'.keys = t.keys ∧ t'.said = t.said := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) {u'}
    (hu : u'.D = u.D ∧ u'.shown = u.shown ∧ u'.vote = u.vote ∧ u'.stated = u.stated ∧ u'.earlier = u.earlier ∧ u'.text = u.text ∧
      u'.earlierText = u.earlierText := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    Ready gt gp z sign (w.put n t') n t' B v c sl x wl D r' y u' l₀ := by
  obtain ⟨h₁, h₂, h₃, h₅, h₆, h₇, h₈, h₉, k₁, k₂, k₃, k₄, k₅⟩ := ht
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hr; obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := hu
  exact ⟨⟨A.coded, A.sizes, A.ground, A.slot.congr h₁ h₂, A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ⟨h₁, h₂, h₃, h₅, h₆, h₇⟩ (h₈ ▸ A.base.approved),
    A.dealt.congr (by exact ⟨rfl, rfl, rfl⟩) ⟨h₁, h₂, h₉, k₁, k₂, k₃⟩, 
      ⟨by rw [Records.Typed.Proc.com, r₁, h₁, h₂]; exact A.holds.members, by rw [Records.Typed.Proc.com, r₁, r₂, h₁, h₂, k₄]; exact A.holds.got⟩⟩,
    A.room, List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.proc).1, k₅ ▸ A.said, hv, A.past, A.apart, A.log,
    by rw [Records.Typed.Proc.com, h₁, h₂, h₃]; exact A.who, A.same, A.batch, by rw [u₁, u₂, u₃, u₄, u₅, u₆, u₇, r₁, r₃, r₄]; exact A.pub⟩
theorem put_same (hp : w.s.procs[n]? = some t) : w.put n t = w := by
  simp only [World.put, Records.Typed.set_same hp]
/-- A statement with its tags, made on both sides. -/
theorem gives_tagged (F : Facts) (A : Ready gt gp z sign w n t B v c sl x wl D r y u l₀) {u' : Pub p} {r' : Run} {w' : World p κ K} (hb : w'.b = w.b) (hs : w'.s.seeds = w.s.seeds)
    (hu : u'.D = r.members ∧ u'.view = r'.view) (hr : r'.members = r.members ∧ r'.got = r.got) {kind V a e} (hk : kind < 256)
    (hV : kind ≠ 7 → r'.view = digestBytes V) (he : e = gt (.hash (.statement kind B.sid (if kind = 7 then 0 else V) a)))
    {f : Bytes → Bytes → Tr p κ K α} {o w''} (next : Gives gt gp z H E sign (f (digestBytes e) (x.vouch (ora κ gt gp v c sl wl sign) r' kind (digestBytes a)).1) w' o w'') :
    x.statement (ora κ gt gp v c sl wl sign) r' kind (digestBytes a) = digestBytes e ∧
    (seen κ gt gp).digest 17 (statementText y u' kind (digestBytes a)) = digestBytes e ∧
    Gives gt gp z H E sign (do let s ← statementT κ K wd y u' kind (digestBytes a); let τ ← tagsT κ K wd y u' s (evC gt z w.b (tagsOn t B.sid e)); f s τ) w' o w'' := by
  have e₁ := (A.dealt.statement (gp := gp) (v := v) (c := c) (a := sl) (sign := sign) hk hV a).trans (congrArg _ he.symm)
  have e₂ : (seen κ gt gp).digest 17 (statementText y u' kind (digestBytes a)) = digestBytes e := by
    rw [← e₁, statementText, A.batch.1, hu.2]; rfl
  refine ⟨e₁, e₂, (Gives.dig _ _).bind ?_⟩
  rw [e₂]
  refine .bind (hb ▸ F.tags p κ K gt gp z H E sign w' t B v c sl x wl r D y u' e
    ⟨A.coded, A.sizes, hs ▸ A.ground, hs ▸ A.slot, A.base, A.dealt, A.holds⟩ A.batch.1 A.who.2.1 A.who.2.2.2.2.2.2.1 hu.1) ?_
  simpa only [Member.vouch, e₁, hr.1, hr.2] using next
theorem length_text (A : Ready gt gp z sign w n t B v c sl x wl D r y u l₀) {u' : Pub p} (h : u'.view.length = 64) (kind) (a : Digest) : (statementText y u' kind (digestBytes a)).length = 193 := by
  rw [statementText, A.batch.1, A.dealt.sid]; split_ifs <;> simp [zeros, h]
end Gyre.Party.Many
