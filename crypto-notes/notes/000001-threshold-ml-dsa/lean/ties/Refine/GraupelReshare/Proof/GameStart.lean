import Refine.GraupelReshare.Proof.GameSilent
import Refine.GraupelReshare.Proof.Greet
/-! # Round 1 in the game, and the steps that the relay answers itself -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
variable {s : Seat D.L} {m : D.Machine} {x : D.model.State} {w : D.Record} {started : ℕ → Prop} {r : ℕ}
  {y : Command D.τ ⊕ Input ⊕ Msg Capsule} {next : Output ⊕ Reply Capsule → D.Record}
namespace GameStart
theorem seated (ek : Seat D.L → Capsule) (a : D.L.Place) : ∃ y, Seats ek y a := by
  have := usize_big; have hs := D.sizes a; have := D.short; have := a.2
  let key (j : ℕ) : alloc.vec.Vec U8 := .from (unbytes (List.ofFn (ek (a, .ofNat 128 j)))) (by
    rw [unbytes_length, List.length_ofFn]; omega)
  refine ⟨⟨unbyte ⟨D.L.t a, by omega⟩, ⟨BitVec.ofNat 64 a.val⟩, .from ((List.range (D.L.n a)).map key) (by
    rw [List.length_map, List.length_range]; omega)⟩, rfl, ?_, ?_⟩
  · show (BitVec.ofNat 64 a.val).toNat = _; rw [BitVec.toNat_ofNat]; omega
  · rw [alloc.vec.Vec.from_val, List.map_map]
    exact List.map_congr_left fun j _ => by simp only [key, Function.comp, alloc.vec.Vec.from_val, bytes_unbytes]
theorem grouped (d : Digest) (t : Table) (a : D.L.Place) : ∃ k : graupel.key.GroupKey, dig k.handle = d ∧
    k.threshold.val = D.L.t a ∧ k.parties.val = D.L.n a ∧ bytes k.public_key.val = t.pk.encode ∧ k.table = (D.load t).hash := by
  have hs := D.sizes a
  have l : t.pk.encode.length = 1952 := by rw [PK.encode_form, bitPack, List.length_append, List.length_ofFn, List.length_ofFn]
  exact ⟨⟨arr 64#usize d, unbyte ⟨D.L.t a, by omega⟩, unbyte ⟨D.L.n a, by omega⟩, arr 1952#usize (fix _ t.pk.encode), _⟩,
    fixed_arr 64#usize _, rfl, rfl, (bytes_arr 1952#usize _).trans (ofFn_fix _ _ l), rfl⟩
theorem vectored (n : D.L.Place → Digest) (q : Reshare.Request D.L) :
    ∃ v, Refine.Graupel.Deployment.vector (taskOf n q) = some v ∧ bytes v.deref.val = taskOf n q := by
  have := usize_big; have := card_le q.signers
  exact ⟨_, dif_pos (by simp only [taskOf, List.length_append, List.length_ofFn, numbers_length]; omega),
    by simp [alloc.vec.Vec.deref]⟩
variable {D W}
theorem action_eq (h : D.SeatRel W s m x w started) {c q} (hc : D.request w.pub.1.pk c = some q) :
    action (CT := Capsule) x.1 (.inl c) = some (.start q) ∧ D.signed w.pub.1.pk s c = none := by
  rcases c with _ | ⟨a, b, _ | ⟨S, d⟩⟩ | _ | _ | _ <;> simp only [request, reduceCtorEq] at hc
  split at hc <;> cases hc
  exact ⟨by rw [action, h.table]; exact if_pos ‹_›, rfl⟩
theorem model_refuse (h : D.SeatRel W s m x w started) {c q} (hc : D.request w.pub.1.pk c = some q)
    (hn : ¬ (q.Admits ∧ (x.1.role q).isSome)) (seed : Seed) : D.modelStep W x r (.inl c) seed = ((.inr .refused, []), x) := by
  unfold modelStep Core.step
  rw [(action_eq h hc).1]
  dsimp only
  split
  · rw [show x.1.role q = none from Option.not_isSome_iff_eq_none.1 fun e => hn ⟨‹_›, e⟩]; rfl
  · rfl
theorem model_greet (h : D.SeatRel W s m x w started) {c q me} (hc : D.request w.pub.1.pk c = some q) (ha)
    (h1 : q.Admits) (h2 : x.1.role q = some me) (seed : Seed) :
    let z := (D.setting W w.pub h.valid ha).run x.1 x.2.1 (greet x.1 r q me) seed
    D.modelStep W x r (.inl c) seed = ((.inr z.1.1, Reshare.notes x.1.table.pk (.inr z.1.1)), z.1.2, z.2, x.2.2) := by
  intro z
  have e := run_map (C := D.setting W w.pub h.valid ha) (c := x.1) (g := x.2.1) (s := seed)
    (Prod.map (Sum.inr (α := Output)) id) (greet x.1 r q me)
  unfold modelStep Core.step
  rw [(action_eq h hc).1]
  dsimp only
  rw [if_pos h1, h2, h.ek.1]
  exact congrArg (fun z : ((Output ⊕ Reply Capsule) × Core D.E D.L) × Reshare.Ring D.M.kem =>
    ((z.1.1, Reshare.notes x.1.table.pk z.1.1), z.1.2, z.2, w.pub.2)) e
/-- What the crate and the model do on a request. -/
theorem start_cases (h : D.SeatRel W s m x w started) (hR : Participants) (q : Reshare.Request D.L) (seed : Seed) :
    let P := D.Apart w.pub.2 ∧ (s.1 ≠ q.old →
      D.F.hash (.inr (.group w.pub.1.toPublished (D.L.t q.old) (D.L.n q.old) (w.offered s))) = q.handle)
    let me := if s.1 = q.old then oldNo s.2 else newNo s.2
    D.start W s r q seed m = ((none, []), m) ∧ (P → ¬ (q.Admits ∧ (x.1.role q).isSome)) ∨
    ∃ hp : P, q.Admits ∧ x.1.role q = some me ∧ ∃ k b,
      let z := (D.setting W w.pub h.valid hp.1).run x.1 x.2.1 (greet x.1 r q me) seed
      D.start W s r q seed m = ((some b, []), { m with runs := update m.runs r k }) ∧ said z.1.1 = some b ∧
        RunRel (D.setting W w.pub h.valid hp.1) z.1.2 z.2 r k (some (q, me, .two)) := by
  intro P me
  obtain ⟨old, e1, ho⟩ := some'_eq (seated D m.ek q.old)
  obtain ⟨new, e2, hn⟩ := some'_eq (seated D m.ek q.new)
  obtain ⟨v, e3, hv⟩ := vectored D (D.names m.ek) q
  obtain ⟨k₀, e4, g1, g2, g3, g4, g5⟩ := some'_eq (grouped D m.offered m.sign.table q.old)
  obtain ⟨i, e5, hi⟩ := some'_eq (P := (Names · s.2)) ⟨unbyte ⟨s.2.val + 1, by omega⟩, rfl⟩
  have hseat := h.seat
  have holds : ∀ st ∈ x.1.held, s.2.val < D.L.n s.1 → m.sign.share.isSome := fun st hst hl => by
    obtain ⟨i1, -, -, i4, -⟩ := h.held st hst
    obtain ⟨k, hk, -⟩ := i4.share.1 (show st.secrets.id.val < D.L.n s.1 from i1 ▸ hl)
    simp [hk]
  have shape (ha) (me : Number) : let z := (D.setting W w.pub h.valid ha).run x.1 x.2.1 (greet x.1 r q me) seed
      (D.setting W w.pub h.valid ha).role z.1.2 r = some ⟨q, me, seed⟩ ∧ z.1.2.seat = x.1.seat ∧ z.1.2.held = x.1.held := by
    intro z
    have e : z = _ := Greet.run_greet (D.setting W w.pub h.valid ha) x.1 x.2.1 r q me seed
    rw [e]
    exact ⟨by simp [Setting.role, Core.put], rfl, rfl⟩
  have fx : fixed 48 (arr 48#usize seed).val = seed := fixed_arr 48#usize seed
  have hdk : Are (arr 64#usize m.host).val x.2.1.dk := h.keys.1 ▸ bytes_arr 64#usize _
  unfold start
  rw [e1, e2, e3]
  rw [h.ek.2] at ho hn hv
  by_cases ha : D.Apart w.pub.2
  swap
  · refine .inl ⟨?_, fun p => (ha p.1).elim⟩
    rcases m.sign.share with _ | k
    · simp only [e4, e5, h.ek.2, ha, false_and, if_false]
    · simp only [e4, e5, h.ek.2, ha, false_and, if_false]
  obtain ⟨h1, h2, -⟩ := hR.1 (D.setting W w.pub h.valid ha) x.1 x.2.1 r h.table
  rcases hsh : m.sign.share with _ | k
  · simp only [e4, e5, h.ek.2, ha, true_and]
    split
    swap
    · rename_i hg
      refine .inl ⟨rfl, fun _ ⟨a, b⟩ => ?_⟩
      unfold Core.role at b
      split at b
      · rename_i c
        obtain ⟨st, hst⟩ : ∃ st, x.1.held = some st := by cases e : x.1.held <;> simp_all
        have := holds st hst (by have := a.1 _ c.2.1; rw [← c.1, hseat] at this; exact this)
        simp [hsh] at this
      · split at b
        · rename_i c; rw [hseat] at c; exact hg ⟨c.1, c.1 ▸ c.2.1⟩
        · cases b
    rename_i hg
    have hnone : x.1.held = none := by
      rcases e : x.1.held with _ | st
      · rfl
      · simpa [hsh] using holds st e hg.2
    have stands := h.stands ha hg.2
    obtain ⟨a, d, S, b⟩ := q
    obtain rfl : b = x.1.seat.1 := by rw [hseat]; exact hg.1.symm
    rw [h.loaded] at g4 g5
    have named : Named (D.X W).toExt k₀ (D.F.hash (.inr (.group w.pub.1.toPublished (D.L.t a) (D.L.n a) (w.offered s)))) :=
      fun z hz => by simpa only [g1, g2, g3, h.offered] using D.key_id W _ k₀ z g4 g5 hz
    obtain ⟨out, e, hout⟩ := spec_imp_exists (((h2 h.names (arr 64#usize m.host) (arr 32#usize m.hk) i m.standing k₀ old new v.deref
      (arr 48#usize seed) a _ hdk ((bytes_arr 32#usize _).trans (congrArg List.ofFn h.keys.2.1)) named g4 (hseat ▸ stands) ho hn).2 g5).1 d S (hseat ▸ hi) hv)
    rw [h.loaded]
    rcases out with ⟨st, msg⟩ | k
    · obtain ⟨⟨⟨f1, f2, -⟩, f3, -⟩, f4, f5, -⟩ := hout
      have ne : s.1 ≠ a := fun z => by have : a < x.1.seat.1 := f1.2.2; rw [hseat, z] at this; exact lt_irrefl _ this
      have hme : me = newNo x.1.seat.2 := by rw [hseat]; exact if_neg ne
      rw [fx, ← hme] at f4 f5
      obtain ⟨s1, s2, -⟩ := shape ha me
      exact .inr ⟨⟨ha, fun _ => f2.symm⟩, f1, hme ▸ f3, _, _, after_ok e, f4, f5, ⟨_, s1⟩, congrArg (·.1) s2, hme.trans (by rw [s2])⟩
    · refine .inl ⟨after_err e, fun p ⟨f1, f2⟩ => hout.2 ⟨⟨f1, (p.2 fun z => ?_).symm, g2, g3⟩, ?_, hseat ▸ h.keys.2.2⟩⟩
      · have : a < x.1.seat.1 := f1.2.2; rw [hseat, z] at this; exact lt_irrefl _ this
      · unfold Core.role at f2 ⊢
        rw [if_neg fun c => by have := c.2.2; rw [hnone] at this; cases this] at f2 ⊢
        split at f2
        · exact if_pos ‹_›
        · cases f2
  · obtain ⟨st, hst⟩ : ∃ st, x.1.held = some st := by
      rcases e : x.1.held with _ | st
      · simpa [hsh] using (h.unheld e).2.1
      · exact ⟨st, rfl⟩
    have old_role : (x.1.role q).isSome → x.1.seat.1 = q.old ∧ x.1.role q = some (oldNo x.1.seat.2) ∧
        st.secrets.handle = q.handle := fun b => by
      unfold Core.role at b ⊢
      split at b
      · rename_i c; exact ⟨c.1, if_pos c, by simpa [hst] using c.2.2⟩
      · rw [if_neg (by simp [hst])] at b; cases b
    simp only [e4, e5, h.ek.2, ha, true_and]
    split
    swap
    · rename_i other
      refine .inl ⟨?_, fun _ b => other (hseat ▸ (old_role b.2).1)⟩
      split
      swap
      · rfl
      rename_i hg
      have stands := h.stands ha hg.2
      obtain ⟨a, d, S, b⟩ := q
      obtain rfl : b = x.1.seat.1 := by rw [hseat]; exact hg.1.symm
      rw [h.loaded] at g4 g5
      obtain ⟨out, e, hout⟩ := spec_imp_exists (((h2 h.names (arr 64#usize m.host) (arr 32#usize m.hk) i m.standing k₀ old new v.deref
        (arr 48#usize seed) a _ hdk ((bytes_arr 32#usize _).trans (congrArg List.ofFn h.keys.2.1))
        (fun z hz => D.key_id W _ k₀ z g4 g5 hz) g4 (hseat ▸ stands) ho hn).2 g5).1 d S (hseat ▸ hi) hv)
      rw [h.loaded]
      rcases out with ⟨st', msg⟩ | k
      · exact (other (hseat ▸ (old_role (Option.isSome_of_mem hout.1.2.1)).1)).elim
      · exact after_err e
    rename_i hg
    obtain ⟨i1, i2, -, i4, i5⟩ := h.held st hst
    have hl : st.secrets.id.val < D.L.n s.1 := by_contra fun z => by simpa [hsh] using i4.share.2 (not_lt.1 z)
    obtain ⟨k', hk', ⟨⟨b1, b2, b3, b4⟩, b5, b6, b7, b8, b9, -⟩, -⟩ := i4.share.1 hl
    obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hsh)
    have hT : k'.group.threshold.val = D.L.t s.1 := b1.trans i4.dealt.T
    have hN : k'.group.parties.val = D.L.n s.1 := b2.trans i4.dealt.N
    have b5' : k'.party.val = st.secrets.id.val + 1 := b5
    have sz := D.sizes s.1
    have keeps : (D.setting W w.pub h.valid ha).Keeps x.1 x.2.1 k' := by
      refine ⟨st, hst, ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, ⟨_, b6⟩, b2 ▸ b7⟩,
        fun z hz => ?_, by rw [hseat, ← i1]; exact b5, b6, fun j hj hne => b8 j (b2 ▸ hj) (by rw [hseat, ← i1] at hne; exact hne),
        by rw [hseat, ← i1]; exact b9⟩
      have := b4 z hz
      rwa [show (Refine.Graupel.Deployment.setting _ _ _ i4.dealt hl).X = (D.X W).toExt from D.signer_X W w.pub.2 s.1] at this
    obtain ⟨a, d, S, b⟩ := q
    obtain rfl : a = x.1.seat.1 := by rw [hseat]; exact hg.symm
    obtain ⟨out, e, hout⟩ := spec_imp_exists ((h1 h.names k' (arr 64#usize m.host) old new v.deref (arr 48#usize seed) b st
      keeps hst hdk ho hn).1 d S hv)
    have hme : me = oldNo x.1.seat.2 := by rw [hseat]; exact if_pos hg
    rcases out with ⟨st', msg⟩ | k
    · obtain ⟨⟨⟨f1, -⟩, f3, -⟩, f4, f5⟩ := hout
      rw [fx, ← hme] at f4 f5
      obtain ⟨s1, s2, s3⟩ := shape ha me
      exact .inr ⟨⟨ha, fun z => (z hg).elim⟩, f1, hme ▸ f3, _, _, after_ok e, f4, f5, ⟨_, s1⟩, congrArg (·.1) s2, hme.trans (by rw [s2]),
        by rw [s3, hst]; rfl⟩
    · refine .inl ⟨after_err e, fun _ ⟨f1, f2⟩ => hout.2 ⟨⟨f1, (old_role f2).2.2.symm, hseat ▸ hT, hseat ▸ hN⟩,
        (old_role f2).2.1, hseat ▸ (i5 k' hsh).1, hseat ▸ (i5 k' hsh).2, hseat ▸ h.keys.2.2⟩⟩
end GameStart
open GameStart
/-- A request to reshare. -/
theorem start_command (h : D.SeatRel W s m x w started) (hR : Participants) (c : Command D.τ) (hs : ¬ started r) (q : Reshare.Request D.L)
    (hc : D.request w.pub.1.pk c = some q) (ha : act w s r (.inl c) = .forward y next) :
    Coupled (D.Same W s r w started next) 1 0 ((unif Seed).map (D.step W s r (.inl c) · m)) ((unif Seed).map (D.modelStep W x r y)) := by
  refine Coupled.map ((Coupled.refl _).mono (fun seed _ e => e ▸ ?_) le_rfl le_rfl)
  have e : D.step W s r (.inl c) seed m = D.start W s r q seed m := by
    unfold step; simp only [h.loaded, hc, Option.elim]
  have hP : D.Passes w s c ↔ D.Apart w.pub.2 ∧ (s.1 ≠ q.old →
      D.F.hash (.inr (.group w.pub.1.toPublished (D.L.t q.old) (D.L.n q.old) (w.offered s))) = q.handle) := by
    simp [Passes, hc, (action_eq h hc).2]
  have mark := h.mark (c :: w.commands) (started_update (r := r))
  show D.Same W s r w started next (D.step W s r (.inl c) seed m) (D.modelStep W x r y seed)
  rw [e]
  unfold act at ha
  dsimp only at ha
  split at ha
  · cases ha
  split at ha
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := Act.forward.inj ha
    rcases start_cases (r := r) h hR q seed with ⟨e1, -⟩ | ⟨hp, -⟩
    · rw [e1]; exact ⟨rfl, mark⟩
    · exact (hn (hP.2 hp)).elim
  rename_i hn
  obtain ⟨rfl, rfl⟩ := Act.forward.inj ha
  rcases start_cases (r := r) h hR q seed with ⟨e1, e2⟩ | ⟨hp, h1, h2, k, b, e1, e2, e3⟩
  · rw [e1, model_refuse h hc (e2 (hP.1 (not_not.1 hn)))]; exact ⟨rfl, mark⟩
  · rw [e1, model_greet h hc hp.1 h1 h2]
    have g := Greet.run_greet (D.setting W w.pub h.valid hp.1) x.1 x.2.1 r q (if s.1 = q.old then oldNo s.2 else newNo s.2) seed
    dsimp only at g
    rw [g] at e2 e3 ⊢
    refine ⟨Prod.ext e2.symm rfl, ?_⟩
    simp only [hc, Option.map_some]
    refine mark.put (by simp) k _ _ _ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (fun q' hq => ⟨update_of_ne hq .., ?_, rfl⟩)
      (fun _ => ?_) (fun _ => e3) fun z => (z hp.1).elim
    · funext j; simp [Greet.after, hq]
    · rcases hh : x.1.held with _ | st
      · exact ((h.unheld hh).2.2.1 r).2
      · exact ((h.held st hh).2.2.2.1.fresh r hs).2.2
end Deployment
end Refine.GraupelReshare
