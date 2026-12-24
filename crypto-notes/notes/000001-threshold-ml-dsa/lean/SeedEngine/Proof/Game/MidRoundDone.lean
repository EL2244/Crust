import SeedEngine.Proof.Game.MidRoundVal
/-! Places that complete. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

namespace RoundDone

/-- What holds of a place that has completed on the view `u`. -/
def Settled (m : Mid G) (P : G.Program) (rid : G.Dg) (B : G.Record) (T : G.Track) (u : G.View) (x : G.Spot) : Prop :=
  (P.Recorded x → T.record x = some (P.term none (m.2.1.world rid B) u.seen x)) ∧
  (Hidden P x → (∀ p, x = .prog p → T.spoil = none ∨ P.Loose p) →
    (∃ v z', m.2.1.log rid x = some (v, z', P.term none (m.2.1.world rid B) u.seen x) ∧
      (v = u.seen ∨ ∃ p, x = .prog p ∧ P.Formed p))) ∧
  (P.IsSum x → ∑ l ∈ P.senders x \ G.corrupt, uncut P B (msg m.1 (P.when x) u.now l) l x =
    P.term none (m.2.1.world rid B) u.seen x +
      P.offset T (m.1.table P) (fun j => if j ∈ G.corrupt then m.2.1.F.store.at (some j) else 0) u x +
      match x with
      | .prog p => ∑ l ∈ P.senders (.prog p) \ G.corrupt, ((B.terms p l).map Prod.fst).getD 0
      | _ => 0)

theorem upto_self (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]

theorem no_owner {P : G.Program} {x : G.Spot} {j : G.H} (hj : j ∈ P.senders x) : P.owner x = none := by
  cases e : P.owner x with
  | none => rfl
  | some l => rw [senders_of_owner e] at hj; exact absurd hj (notMem_empty _)

theorem recorded_of_hidden {P : G.Program} {x : G.Spot} (h0 : P.when x ≠ 0) (ho : P.owner x = none) (hx : Hidden P x) :
    P.Recorded x := by
  cases x with
  | prog p =>
    have hm : P.Matched p := hx
    refine ⟨h0, ?_, ?_, fun j e => (by rw [ho] at e; cases e), Pack.prog_not_bundle p⟩
    · rintro ⟨q, S, a, ws, c, b, e, r⟩
      cases e; unfold Program.Matched at hm; rw [r] at hm; exact hm
    · rintro ⟨q, e, ⟨j, a, r⟩ | ⟨j, a, r, -⟩⟩
      · cases e; unfold Program.Matched at hm; rw [r] at hm; exact hm
      · cases e; simp only [Program.owner, r] at ho; cases ho
  | _ => exact hx

theorem new_offset (P : G.Program) (u : G.View) (x : G.Spot) :
    P.offset (newTrack m i h B T y u' w pt) ((newMid m i n h B T hit y u' w z pt m.2.2).1.table P)
      (fun j => if j ∈ G.corrupt then (newMid m i n h B T hit y u' w z pt m.2.2).2.1.F.store.at (some j) else 0) u x =
    P.offset T (m.1.table P) (fun j => if j ∈ G.corrupt then m.2.1.F.store.at (some j) else 0) u x := by
  rw [new_F, rFunc_store]; rfl

theorem new_log_some {x : G.Spot} {l} (e : m.2.1.log h.rid x = some l) :
    (newMid m i n h B T hit y u' w z pt m.2.2).2.1.log h.rid x = some l := by
  rw [new_log]
  split_ifs
  · rw [e]; rfl
  · cases x with
    | part j k =>
      dsimp only
      split_ifs
      · rw [e]; rfl
      · exact e
    | _ => exact e

/-- A place that was closed before the round keeps what it had. -/
theorem keep (c : At X M m Γ i n h B T y) {x : G.Spot} (hc : Closed m Γ h.rid x) (ho : h.P.owner x = none) {u : G.View}
    (s : Settled m h.P h.rid B T u x) :
    Settled (newMid m i n h B T hit y u' w z pt m.2.2) h.P h.rid (rEnter m i h B T y u' w).2 (newTrack m i h B T y u' w pt) u x := by
  have away : ¬ (h.P.when x = h.v.len + 1 ∧ i ∈ h.P.senders x) := fun a =>
    c.hs.open_place c.hX c.hh c.hp a.1 (.inr a.2) hc
  have terms : ∀ p l, x = .prog p → (rEnter m i h B T y u' w).2.terms p l = B.terms p l := fun p l e =>
    rEnter_terms_ne c p l fun a => away (by
      subst e
      obtain ⟨_, S, f, ws, k, b, e, r⟩ := a.2.1
      cases e
      exact ⟨by simp only [Program.when, r]; exact a.2.2.1, a.2.2.2⟩)
  unfold Settled
  rw [new_world, rEnter_world, new_offset]
  refine ⟨fun r => ?_, fun a b => ?_, fun hs => ?_⟩
  · show rRecord m i h T _ _ x = _
    unfold rRecord
    rw [if_neg fun a => c.shut (.inl a.2) hc, if_neg fun a => by rw [ho] at a; cases a.2.2]
    exact s.1 r
  · obtain ⟨v, z', e, k⟩ := s.2.1 a b
    exact ⟨v, z', new_log_some e, k⟩
  · have := s.2.2 hs
    have e1 : ∀ l ∈ h.P.senders x \ G.corrupt, uncut h.P (rEnter m i h B T y u' w).2
        (msg (newMid m i n h B T hit y u' w z pt m.2.2).1 (h.P.when x) u.now l) l x =
        uncut h.P B (msg m.1 (h.P.when x) u.now l) l x := fun l hl => by
      have ne : ¬ (h.P.when x = h.v.len + 1 ∧ u.now = h.v.now ∧ l = i) := fun a => away ⟨a.1, a.2.2 ▸ (mem_sdiff.1 hl).1⟩
      rw [new_msg, if_neg ne]
      cases x with
      | prog p => simp only [uncut, terms p l rfl]
      | _ => rfl
    rw [sum_congr rfl e1, this]
    cases x with
    | prog p => simp only [terms p _ rfl]
    | _ => rfl

theorem getD_sub {A : Type} [AddCommGroup A] (o : Option (A × A)) :
    (o.map fun a => a.1 - a.2).getD 0 = (o.map Prod.fst).getD 0 - (o.map Prod.snd).getD 0 := by
  cases o <;> simp

/-- The sum of the messages at a sum place that completes in this round. -/
theorem fresh_sum (c : At X M m Γ i n h B T y) {x : G.Spot} (he : rEnds m i h x) (hs : h.P.IsSum x) :
    ∑ l ∈ h.P.senders x \ G.corrupt, uncut h.P (rEnter m i h B T y u' w).2
      (msg (newMid m i n h B T hit y u' w z pt m.2.2).1 (h.v.len + 1) h.v.now l) l x =
    h.P.term none (m.2.1.world h.rid B) h.v.seen x + rKappa m h T x +
      match (generalizing := false) x with
      | .prog p => ∑ l ∈ h.P.senders (.prog p) \ G.corrupt, (((rEnter m i h B T y u' w).2.terms p l).map Prod.fst).getD 0
      | _ => 0 := by
  have hi' := (Pack.sender_of_ends (Pack.not_bundled_of_sum hs) he.2).1
  have hi : i ∈ h.P.senders x \ G.corrupt := mem_sdiff.2 ⟨hi', c.run.honest.1⟩
  obtain ⟨p, S, f, ws, k, b, rfl, r⟩ := id hs
  have hr : h.P.round p = h.v.len + 1 := by have := he.1; simpa only [Program.when, r] using this
  obtain ⟨all, off⟩ := rOffset_ends (u' := u') c hs he
  have own := (rEnter_terms (u' := u') (w := w) (pt := pt) c hs hr hi').1
  have rest : ∀ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i,
      (rEnter m i h B T y u' w).2.terms p l = B.terms p l := fun l hl =>
    rEnter_terms_ne c p l fun a => (mem_erase.1 hl).1 a.1
  simp only [uncut, if_pos hs]
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, own, sum_congr rfl fun l hl => by rw [rest l hl],
    sum_congr rfl (f := fun l => (((rEnter m i h B T y u' w).2.terms p l).map Prod.fst).getD 0) fun l hl => by rw [rest l hl]]
  simp only [Option.map_some, Option.getD_some, rShown, if_pos all, getD_sub, sum_sub_distrib]
  rw [add_assoc _ (h.P.summed _ _ p), off]
  abel

/-- A place that completes in this round. -/
theorem fresh (c : At X M m Γ i n h B T y) {x : G.Spot} (he : rEnds m i h x) :
    Settled (newMid m i n h B T hit y u' w z pt m.2.2) h.P h.rid (rEnter m i h B T y u' w).2 (newTrack m i h B T y u' w pt)
      h.v x := by
  have ho := owner_of_ends he.2
  have np : ∀ j k, x ≠ .part j k := fun j k e => by subst e; cases ho
  have h0 : h.P.when x ≠ 0 := by rw [he.1]; omega
  have tau : h.P.Recorded x → newTau m i h B T u' x = h.P.term none (m.2.1.world h.rid B) h.v.seen x := fun r => by
    rw [newTau_true c r (.inl he) np, actual_none ho]
  unfold Settled
  rw [new_world, rEnter_world, new_offset, he.1]
  refine ⟨fun r => ?_, fun a b => ?_, fresh_sum c he⟩
  · show rRecord m i h T _ _ x = _
    unfold rRecord
    rw [if_pos ⟨r, he⟩, tau r]
  · have r := recorded_of_hidden h0 ho a
    by_cases hw : x ∈ rWant m i h T
    · refine ⟨h.v.seen, 0, ?_, .inl rfl⟩
      rw [new_log, if_pos hw, c.unlogged (.inl hw)]
      simp only [rU, if_pos hw, actual_none ho]; rfl
    · have nw : ¬ Wanted h.P T x := fun k => hw (mem_filter.2 ⟨mem_univ _, r, .inl he, k⟩)
      cases x with
      | prog p =>
        have hm : h.P.Matched p := a
        have sp : T.spoil = none := by
          rcases b p rfl with e | e
          · exact e
          · by_contra ne
            exact nw ⟨hm, by rw [if_pos (Option.isSome_iff_ne_none.2 ne)]; exact e⟩
        obtain ⟨d, hd⟩ : ∃ d, T.record (.prog p) = some d := by
          cases e : T.record (.prog p) with
          | none => exact absurd ⟨hm, by rw [sp]; simpa using e⟩ nw
          | some d => exact ⟨d, rfl⟩
        obtain ⟨v, z', e, -⟩ := c.name.matched sp p d (c.req ▸ hm) hd
        have ed : d = h.P.term none (m.2.1.world h.rid B) h.v.seen (.prog p) := by
          rw [← tau r]; simp only [newTau, rTau, sp, hd, Option.getD_some]
        refine ⟨v, z', by rw [← ed]; exact new_log_some e, .inr ⟨p, rfl, ?_⟩⟩
        rcases (c.name.recorded _ _ hd).2 with k | ⟨q, k, -, f, -⟩
        · exact absurd k (c.shut (.inl he))
        · cases k; rw [c.req] at f; exact f
      | part j k => cases ho
      | _ => exact absurd trivial nw

/-- Enough honest parties have an entry for the place to be complete. -/
def Full (P : G.Program) (x : G.Spot) (s : G.H → Option G.Msg) : Prop :=
  (∀ l ∈ P.senders x \ G.corrupt, (s l).isSome) ∧
    (P.Bundled x → #(P.preparers \ G.corrupt) < #(P.earlier s) + Fintype.card G.σ)

/-- A place that is complete after the round completes in it, or was complete before. -/
theorem full_cases (c : At X M m Γ i n h B T y) {x : G.Spot} {g : G.Dg}
    (hd : Full h.P x ((newMid m i n h B T hit y u' w z pt m.2.2).1.sent (h.P.when x) g)) :
    (g = h.v.now ∧ rEnds m i h x) ∨ Full h.P x (m.1.sent (h.P.when x) g) := by
  by_cases a : h.P.when x = h.v.len + 1 ∧ g = h.v.now
  · obtain ⟨a, rfl⟩ := a
    rw [a] at hd ⊢
    by_cases b : h.P.Bundled x
    · have := hd.2 b
      rw [c.earlier_new] at this
      rcases (Nat.lt_succ_iff.1 (show _ < _ + 1 by omega : #(h.P.preparers \ G.corrupt) <
        #(h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)) + Fintype.card G.σ + 1)).eq_or_lt with e | e
      · exact .inl ⟨rfl, a, (Pack.ends_bundled b).2 e.symm⟩
      · exact .inr ⟨fun l hl => by rw [Pack.senders_bundled b] at hl; simp at hl, fun _ => e⟩
    · have old : ∀ l ∈ h.P.senders x \ G.corrupt, l ≠ i → (m.1.sent (h.v.len + 1) h.v.now l).isSome := fun l hl ne => by
        have := hd.1 l hl
        rwa [new_sent, if_neg fun k => ne k.2.2] at this
      by_cases d : i ∈ h.P.senders x
      · exact .inl ⟨rfl, a, .inl ⟨d, fun l hl => old l (mem_of_mem_erase hl) (mem_erase.1 hl).1⟩⟩
      · exact .inr ⟨fun l hl => old l hl fun e => d (e ▸ (mem_sdiff.1 hl).1), fun k => absurd k b⟩
  · refine .inr ?_
    rwa [show (newMid m i n h B T hit y u' w z pt m.2.2).1.sent (h.P.when x) g = m.1.sent (h.P.when x) g from
      funext fun l => by rw [new_sent, if_neg fun k => a ⟨k.1, k.2.1⟩]] at hd

end RoundDone
open RoundDone

/-- The field on completed places, for each run `k` on this name after the round. -/
theorem done_new (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) {j : G.H} {n' : ℕ} {k : Past G}
    (hk : (newGhost m Γ i n h B T y u' w pt).hist j n' = some k) (e : k.rid = h.rid) (hj : j ∈ k.P.preparers) (x : G.Spot) (h0 : k.P.when x ≠ 0)
    (h1 : k.P.when x ≤ k.sent) (h2 : Serves k.P j x) (hd : Done (newMid m i n h B T hit y u' w z pt m.2.2).1 k x) :
    let m' := (newMid m i n h B T hit y u' w z pt m.2.2)
    let B' := (rEnter m i h B T y u' w).2
    let T' := newTrack m i h B T y u' w pt
    let u := (k.on (k.P.when x)).view
    let τ := k.P.term none (m'.2.1.world k.rid B') u.seen x
    (k.P.Recorded x → T'.record x = some τ) ∧
    (Hidden k.P x → (∀ p, x = .prog p → T'.spoil = none ∨ k.P.Loose p) → (∃ v z', m'.2.1.log k.rid x = some (v, z', τ) ∧
      (v = u.seen ∨ ∃ p, x = .prog p ∧ k.P.Formed p))) ∧
    (k.P.IsSum x → ∑ l ∈ k.P.senders x \ G.corrupt, uncut k.P B' (msg m'.1 (k.P.when x) u.now l) l x =
      τ + k.P.offset T' (m'.1.table k.P) (fun j => if j ∈ G.corrupt then m'.2.1.F.store.at (some j) else 0) u x +
        match (generalizing := false) x with
        | .prog p => ∑ l ∈ k.P.senders (.prog p) \ G.corrupt, ((B'.terms p l).map Prod.fst).getD 0
        | _ => 0) := by
  show Settled (newMid m i n h B T hit y u' w z pt m.2.2) k.P k.rid _ _ (k.v.upto (k.P.when x - 1)) x
  rw [new_hist] at hk
  split_ifs at hk with own
  · obtain ⟨rfl, rfl⟩ := own
    obtain rfl := Option.some.inj hk
    change h.P.when x ≤ h.sent + 1 at h1
    change Serves h.P j x at h2
    change Settled _ h.P h.rid _ _ (h.v.upto (h.P.when x - 1)) x
    have hd' : h.P.owner x = none ∧
        Full h.P x ((newMid m j n' h B T hit y u' w z pt m.2.2).1.sent (h.P.when x) (h.label (h.P.when x))) := hd
    rcases full_cases c hd'.2 with ⟨-, he⟩ | f
    · have := fresh (hit := hit) (u' := u') (w := w) (z := z) (pt := pt) c he
      rwa [he.1, Nat.add_sub_cancel, upto_self]
    · by_cases a : h.P.when x = h.v.len + 1
      · have b : h.label (h.P.when x) = h.v.now := by rw [a, Past.label, Nat.add_sub_cancel, upto_self]
        rw [b, a] at f
        rcases h2 with h2 | h2
        · have := f.1 j (mem_sdiff.2 ⟨h2, c.run.honest.1⟩)
          rw [c.unsent _ rfl] at this; cases this
        · obtain ⟨l, n₁, k, hk, hp, le, eP, er, ev, r, dn⟩ := c.packed_peer h2 a (f.2 h2)
          have k0 : k.P.when x ≠ 0 := by rw [eP]; omega
          have k1 : k.P.when x ≤ k.sent := by rw [eP]; omega
          have s : Settled m k.P k.rid B T (k.v.upto (k.P.when x - 1)) x := r.done hp x k0 k1 (.inr (eP ▸ h2)) dn
          rw [eP, er, a, Nat.add_sub_cancel, ev] at s
          rw [a, Nat.add_sub_cancel, upto_self]
          exact keep c ⟨l, n₁, k, hk, er, hp, k0, k1, .inr ⟨.inr (eP ▸ h2), dn⟩⟩ hd'.1 s
      · have le : h.P.when x ≤ h.sent := by rw [c.sent] at h1 ⊢; omega
        have dn : Done m.1 h x := ⟨hd'.1, f⟩
        exact keep c ⟨j, n', h, c.hh, rfl, hj, h0, le, .inr ⟨h2, dn⟩⟩ hd'.1 (c.run.done hj x h0 le h2 dn)
  · obtain ⟨B₀, T₀, a₀, b₀, r⟩ := c.hs.run j n' k hk
    rw [e, c.hB, Option.some.injEq] at a₀; rw [e, c.hT, Option.some.injEq] at b₀; subst a₀ b₀
    have eP : k.P = h.P := by show k.L.req.prog = h.L.req.prog; rw [← r.record.2.1, c.req]
    have len : k.P.when x - 1 ≤ k.v.len := by
      have := r.count
      rw [if_neg fun a => own (by cases a; exact ⟨rfl, rfl⟩)] at this
      omega
    have hd' := hd
    unfold Done at hd'
    rw [eP] at hd' len
    rcases full_cases c hd'.2 with ⟨a, he⟩ | f
    · have u : k.v.upto (h.P.when x - 1) = h.v := by
        have := (c.hs.same_label c.hX hk c.hh len le_rfl (by rw [upto_self]; exact a)).2.2.2
        rwa [upto_self] at this
      rw [eP, e, u]
      exact fresh c he
    · have dn : Done m.1 k x := by unfold Done; rw [eP]; exact ⟨hd'.1, f⟩
      have s : Settled m k.P k.rid B T (k.v.upto (k.P.when x - 1)) x := r.done hj x h0 h1 h2 dn
      rw [eP, e] at s ⊢
      exact keep c ⟨j, n', k, hk, e, hj, h0, h1, .inr ⟨h2, dn⟩⟩ hd'.1 s

end SeedEngine.Proof.Game
