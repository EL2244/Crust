import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersStep
/-! # Requests to one signer: what stays -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {s s' : Rec c} {T : Tab c} {B B' : Back c} {t t' : Trace c}
  {τ : Bool} {w : Where c} {i : Fin c.N} {r : Run c.p} {z z' : Holder c} {st st' : State c}

/-- A move whose answer is at hand. -/
theorem take_pure {mv : Move c.p lock} (h1 : isJoin mv = false) (h3 : third mv = false) {v out}
    (e : ∀ C, (answer H GyreHelped.expand slots (tableOf ω C) mv B.s : Host c _) = pure out) (m : Mirror D ω k t B) {t₁ t₂}
    (g : Go D.u τ (back ω w mv B) t₁ (v, B') t₂) : v = out.1 ∧ B' = ⟨out.2, B.T, B.C⟩ ∧ t₂ = t₁ ∧
      ∀ C, B.C.Le C → Reach (tableOf ω C) out.2 ∧ Extends B.s out.2 := by
  obtain ⟨e1, g⟩ := (go_back h1 h3).1 g
  rw [e] at g
  obtain ⟨e2, e3, rfl⟩ := serves_pure.1 g
  obtain ⟨s₁, T₁, C₁⟩ := B'
  subst e1 e2 e3
  refine ⟨rfl, rfl, rfl, fun C le => ?_⟩
  have un : Under B.T (answerAt 0 (tableOf ω C) mv B.s) (v, s₁) := by rw [answerAt_eq h3, e]; rfl
  exact ⟨(m.good C le).reach.tail un.next, Next.extends _ _ _ _ un.next⟩
/-- What every request keeps. -/
structure TakeKept (D : Lot c) (ω : Table c.p lock) (k k' : Notes c) (t' : Trace c) (B' : Back c) : Prop where
  numbered : Numbered D k' t'
  solid : Solid ω B'
  noted : ∀ z, Spot.dig z ∈ t'.read → (z, D.u (.dig z)) ∈ k'.seen
  counts : k'.helpers = B'.s.batches.length ∧ k'.nonces = B'.s.nonces.length
  seen : ∀ y ∈ k'.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t'.read
  stable : Stable k k'
theorem take_common {q v} (m : Mirror D ω k t B) (h : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) :
    TakeKept D ω k k' t' B' := let n := num_step m h nb; ⟨n.numbered, n.solid, n.noted, n.counts, n.seen, n.stable⟩
theorem take_mirror (m : Mirror D ω k t B) (cm : TakeKept D ω k k' t' ⟨s', B.T, B.C⟩) (gr : Grows t t')
    (rc : ∀ C, B.C.Le C → Reach (tableOf ω C) s' ∧ Extends B.s s') (b : B.s.batches <+: s'.batches)
    (same : s'.spent = B.s.spent ∧ s'.said = B.s.said)
    (ks : k'.procs = k.procs ∧ k'.echoes = k.echoes ∧ k'.labels = k.labels ∧ k'.spoken = k.spoken)
    (sg : ∀ C, B.C.Le C → Signers D (tableOf ω C) k' s') : Mirror D ω k' t' ⟨s', B.T, B.C⟩ := by
  refine ⟨cm.numbered, cm.solid, cm.noted, cm.counts, cm.seen,
    fun ρ a u x y h => let ⟨rid, e⟩ := m.cells ρ a u x y h; ⟨rid, e.mono cm.stable⟩, fun C le => ?_⟩
  have G := m.good C le
  exact ⟨(rc C le).1, G.procs.frame G.reach (rc C le).2 b same.1 (fun _ _ _ => by rw [same.2]) ks.1 ks.2.1 cm.stable (.refl _) (.refl _),
    G.labels.frame (fun _ _ => by rw [same.2]) ks.2.2.1 ks.2.2.2 cm.stable (.refl _) (fun _ _ _ _ => rfl) gr, sg C le⟩
/-- Nonces that were given out have one string for each number, and one number for each string. -/
theorem given_number (n : Numbered D k t) {b b' i' r' m} (h : (b, i, r, m) ∈ k.given) (h' : (b', i', r', m) ∈ k.given) :
    b = b' ∧ i = i' ∧ r = r' := by
  have := List.inj_on_of_nodup_map n.once.2 h h' rfl
  simpa using this
theorem given_string (n : Numbered D k t) {b i' r' m m'} (h : (b, i, r, m) ∈ k.given) (h' : (b, i', r', m') ∈ k.given) : m = m' := by
  obtain ⟨-, l, x, h1, h2⟩ := n.given _ _ _ _ h
  obtain ⟨-, l', x', h1', h2'⟩ := n.given _ _ _ _ h'
  have e := n.apart.inj _ h1 _ h1' b h2 h2'
  simp only [signerSpot, Spot.hid.injEq, Point.dig.injEq, Prod.mk.injEq, List.cons.injEq] at e
  exact Sum.inr.inj (c.seed_new (x₁ := .inr m) (x₂ := .inr m') l l' (List.ofFn_injective e.2.2.2.2.1))
theorem given_no (n : Numbered D k t) {b m} (h : (b, i, r, m) ∈ k.given) : (k.signerNo r i b).val = m := by
  obtain ⟨⟨b', i', r', m'⟩, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, h, by simp⟩ :
    (k.given.find? fun x => x.1 = b ∧ x.2.1 = i ∧ x.2.2.1 = r).isSome)
  obtain ⟨rfl, rfl, rfl⟩ : b' = b ∧ i' = i ∧ r' = r := by simpa using List.find?_some hy
  obtain rfl := given_string n (List.mem_of_find?_eq_some hy) h
  rw [Notes.signerNo, hy, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt ((n.given _ _ _ _ h).2.1.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
theorem put_self : (k.put i r z).signers i r = some z := by simp [Notes.put, Book.put]
theorem put_off {i' r'} (ne : (i', r') ≠ (i, r)) : (k.put i r z).signers i' r' = k.signers i' r' := by
  by_cases e : i' = i
  · subst e; simp only [Notes.put, Book.put, update_self]; exact update_of_ne (fun e => ne (by rw [e])) _ _
  · simp only [Notes.put, Book.put, update_of_ne e]
/-- The signers, when one of them changes. -/
theorem take_signers (h : Signers D ω k s) (rc : Reach ω s) (ex : Extends s s') (sb : Stable k k')
    (k1 : ∀ i' r', (i', r') ≠ (i, r) → k'.signers i' r' = k.signers i' r') (k2 : k'.signers i r = some z') (k3 : k'.stored = k.stored)
    (ac : s'.accepted = s.accepted) (e : s'.msg1 = s.msg1 ∧ s'.e2 = s.e2 ∧ s'.v3 = s.v3)
    (nn : ∀ i' r' b m, (i', r') ≠ (i, r) → (b, i', r', m) ∈ k.given → s.nonces[m]? = some (i', true) → s'.nonces[m]? = some (i', true))
    (new : HolderOk D ω k' s' i r z')
    (tk : ∀ i r l lab, (i, r, l, lab) ∈ k'.taken → (i, r, l, lab) ∈ k.taken ∨
      ∃ y, Full k' y ∧ y.2 = lab ∧ l = labelAt D y ∧ r = lab.rid.run ∧ ∃ nm, (i, lab, nm) ∈ s'.takes)
    (tk' : ∀ i lab nm, (i, lab, nm) ∈ s'.takes → (i, lab, nm) ∈ s.takes ∨ ∃ l, (i, lab.rid.run, l, lab) ∈ k'.taken) : Signers D ω k' s' := by
  refine ⟨fun i' r' y hy => ?_, fun i' r' => by rw [k3, ac]; exact h.stored i' r', fun i' r' l lab hm => (tk _ _ _ _ hm).elim (fun o => ?_) id,
    fun i' lab nm hm => (tk' _ _ _ hm).elim (fun o => let ⟨l, e⟩ := h.takes _ _ _ o; ⟨l, sb.lists.2.2.1.subset e⟩) id⟩
  · by_cases c : (i', r') = (i, r)
    · cases c; rw [k2] at hy; cases hy; exact new
    · exact (h.ok i' r' y (k1 _ _ c ▸ hy)).frame rc ex sb (fun b _ m h1 h2 => nn _ _ b m c h1 h2) fun _ _ _ _ => by simp [e]
  · obtain ⟨y, f, e1, e2, e3, nm, e4⟩ := h.taken _ _ _ _ o
    exact ⟨y, f.mono sb, e1, e2, e3, nm, ex.takes.subset e4⟩
theorem take_keys (h : KeyPart st.record s) (e : s'.keys = s.keys ∧ s'.born = s.born ∧ s'.accepted = s.accepted ∧ s'.said = s.said) :
    KeyPart st.record s' := ⟨by rw [e.1, e.2.1, e.2.2.1]; exact h.same, by rw [e.2.2.2]; exact h.said⟩
/-- The code against the book, when one signer changes. -/
theorem take_coded (m : Mirror D ω k t B) (h : Coded D ω k st B) (sb : Stable k k') (ex : Extends B.s s') (b : B.s.batches <+: s'.batches)
    (e : s'.keys = B.s.keys ∧ s'.born = B.s.born ∧ s'.accepted = B.s.accepted ∧ s'.said = B.s.said)
    (live : ¬ st'.failed ∧ ¬ st'.void) (rec' : st'.record = st.record) (cnt : st'.helpers = k'.helpers ∧ st'.nonces = k'.nonces)
    (lg : Logs D k' s' st') (k0 : k'.procs = k.procs) (cp : st'.code.procs = st.code.procs)
    (k1 : ∀ i' r', (i', r') ≠ (i, r) → k'.signers i' r' = k.signers i' r' ∧ st'.code.signers i' r' = st.code.signers i' r')
    (k2 : k'.signers i r = some z') (new : ∀ C, B.C.Le C → ∀ share pk, holderKey GyreHelped.expand slots (tableOf ω C) s' i r = some (share, pk) →
      ∃ y, st'.code.signers i r = some y ∧ SignerOk D (tableOf ω C) k' s' B.T i r z' share pk y) : Coded D ω k' st' ⟨s', B.T, B.C⟩ := by
  refine ⟨live, rec' ▸ take_keys h.keys e, cnt, h.coins.frame sb (.refl _) fun _ _ => rfl, h.cells.frame sb, h.masks.frame sb fun _ _ _ _ => rfl,
    h.pads.frame sb ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, lg, fun C le => ?_⟩
  have G := m.good C le
  refine (h.parties C le).frame G ex sb (.refl _) none (some (i, r)) (fun n _ => ⟨by rw [k0], by rw [cp], fun hn => ?_⟩)
    (fun i' r' ne => k1 i' r' fun x => ne (by rw [x])) nofun ?_
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨mm, o, h1, -⟩ := G.procs.ok n y hy
    obtain ⟨u, hu⟩ := b
    show s'.batches[n]? = B.s.batches[n]?
    rw [← hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]
  · intro q hq
    obtain rfl := Option.some.inj hq
    exact ⟨fun y hy => by rw [k2] at hy; cases hy; exact new C le, fun no => by rw [k2] at no; cases no⟩
/-- A request that changes nothing but the trace. -/
theorem take_idle (m : Mirror D ω k t B) (cm : TakeKept D ω k k t' B) (gr : Grows t t') : Mirror D ω k t' B :=
  take_mirror m cm gr (fun C le => ⟨(m.good C le).reach, .refl _⟩) List.prefix_rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ fun C le => (m.good C le).signers
theorem take_grows {q v} (h : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') : Grows t t' := steady_grows.step _ _ _ _ _ _ _ h
/-- The crate's signer of a holder of the book. -/
theorem take_party (m : Mirror D ω k t B) (h : Coded D ω k st B) (hz : k.signers i r = some z) : ∃ share pk y,
    (∀ C, holderKey GyreHelped.expand slots (tableOf ω C) B.s i r = some (share, pk)) ∧ st.code.signers i r = some y ∧
      ∀ C, B.C.Le C → SignerOk D (tableOf ω C) k B.s B.T i r z share pk y := by
  obtain ⟨⟨share, pk⟩, hk⟩ := Option.isSome_iff_exists.1 ((m.good _ (.refl _)).signers.ok i r z hz).2.1
  have all (C : Cells c) : holderKey GyreHelped.expand slots (tableOf ω C) B.s i r = some (share, pk) :=
    (h.keys.holderKey i r).symm.trans ((h.keys.holderKey i r).trans hk)
  obtain ⟨y, hy, -⟩ := (h.parties _ (.refl _)).signers i r z hz share pk hk
  exact ⟨share, pk, y, all, hy, fun C le => by
    obtain ⟨y', hy', o⟩ := (h.parties C le).signers i r z hz share pk (all C)
    cases hy.symm.trans hy'; exact o⟩
theorem take_perform {a : Ask c} {h v note v' x} (e : @act c D.key (calls D.O) ω st.record h a st.code = ok (v', x)) :
    perform D.key D.g ω a h v st note = (v'.getD v, note (v'.getD v) x { st with code := x }) := by
  unfold perform
  rw [show oraclesOf D.g = D.O from rfl, some?_ok e]
theorem take_pure_inj {α : Type} {a b : α} (h : (pure a : Act c.p lock W.Q W.R α) = pure b) : a = b := Prog.ret.inj h
end Refine.GyreHelpedBatch.Play.Hashed
