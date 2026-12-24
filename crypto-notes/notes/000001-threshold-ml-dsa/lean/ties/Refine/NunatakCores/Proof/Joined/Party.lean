import Refine.NunatakCores.Statement.Joined
import Refine.NunatakCores.Proof.Joined.Order
import Refine.NunatakCores.Proof.Batch
import Refine.NunatakCores.Proof.Party
/-! # A holder with its batches -/
noncomputable section
namespace Refine.NunatakCores.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine (Abort)
open Common (Bytes)
open nunatak_cores.party (Party)
variable [X : nunatak_cores.Ext] {aes : Cipher} {P P' : Party}

omit X in
theorem halts {α : Type} {m : Batch.Halts α} (h : m ≠ .error .missing) (h' : m ≠ .error .dry) : ∃ e, m = .ok e := by
  rcases m with (_ | _) | e
  · exact absurd rfl h'
  · exact absurd rfl h
  · exact ⟨e, rfl⟩
theorem kept (h : Running aes P) (f : FitParty P') (e1 : P'.work = P.work) (e2 : P'.share = P.share) : Running aes P' :=
  ⟨f, h.2.imp (e1.trans ·) fun ⟨y, B, a, b⟩ => ⟨y, B, e1.trans a, e2 ▸ b⟩⟩
theorem failed (h : Failed P P') : P'.work = none ∧ Running aes P' :=
  have : P'.work = none := by rw [h.1]
  ⟨this, h.2.2, .inl this⟩

omit X in
theorem bind_except {α β : Type} {m : Except Abort α} {f : α → Except Abort β} {b} (e : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  rcases m with _ | a
  · cases e
  · exact ⟨a, rfl, e⟩
omit X in
theorem admitted_ok (h : FitParty P) {b s q o places} (e : admitted P b = .ok (s, q, o, places)) :
    q.body.val.length < 2 ^ 32 ∧ attempts o ≤ 64 ∧ ∀ i ∈ places, i < P.pool.items.val.length := by
  unfold admitted at e
  obtain ⟨_, -, e⟩ := bind_except e
  obtain ⟨_, -, e⟩ := bind_except e
  obtain ⟨r, e1, e⟩ := bind_except e
  obtain ⟨_, -, e⟩ := bind_except e
  obtain ⟨o', e2, e⟩ := bind_except e
  obtain ⟨_, -, e⟩ := bind_except e
  obtain ⟨_, -, e⟩ := bind_except e
  obtain ⟨_, -, e⟩ := bind_except e
  obtain ⟨l, e3, e⟩ := bind_except e
  cases e
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · unfold requestOf at e1
    split at e1
    · rename_i x; cases e1; exact x.choose_spec.1.1
    · cases e1
  · unfold orderOf at e2
    split at e2
    · rename_i x; cases e2; simpa [named, attempts] using x.choose_spec.1.count.2
    · cases e2
  · rcases e4 : (memory id P.pool).admits o q.preparers.val with _ | l <;> rw [e4] at e3 <;> cases e3
    simpa [memory] using (Memory.admits_some h.pool.apart e4).1 i hi

theorem join_spec (W : Words64) (h : Running aes P) (b : Slice U8) (fresh) (hj : P.joined.val + 64 < 2 ^ 64) :
    Party.join P fresh b ⦃ _ P' => Running aes P' ⦄ := by
  have J := (joins_holds W P h.1).2 fresh b hj
  rcases e : admitted P (bytes b.val) with why | ⟨s, q, o, places⟩ <;> rw [e] at J
  · exact spec_mono J fun ⟨_, P'⟩ hx => (show P' = P from hx.2) ▸ h
  obtain ⟨hb, ho, hp⟩ := admitted_ok h.1 e
  obtain ⟨_, -, k⟩ := spec_imp_exists (admitParty_spec W h.1 b)
  rw [e] at k
  obtain ⟨-, -, -, v, -, ev⟩ := k
  have held : ∀ y ∈ v.deref.val.filterMap fun i => P.pool.items.deref.val[i.val]?.map (·.item), Red y.points.val ∧ ∀ a ∈ y.g.val, a.val < 8 := by
    intro y hy
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hi
    have := h.1.pool.items (NunatakCores.kept z) (List.mem_map_of_mem (by simpa using List.mem_of_getElem? hz))
    exact ⟨this.1.points.2, this.2⟩
  obtain ⟨x, ex, l, el, m⟩ := spec_imp_exists (Prep.starts_holds W P.share P.keys s q o P.pool.items.deref v.deref fresh h.1.keys.1 hb ho
    (fun i hi => by simpa using hp i.val (ev ▸ List.mem_map_of_mem (by simpa using hi))) held)
  refine spec_mono (J v.deref x (by simpa using ev) ex) fun ⟨r, P'⟩ k => ?_
  rcases x with ⟨B, out⟩ | why
  · rcases es : Prep.start P.share P.keys s q o _ (bytes fresh.val) l with _ | ⟨y, out'⟩ <;> rw [es] at m <;> simp only [Matches] at m
    obtain ⟨-, -, k1, -, k2⟩ := k
    refine ⟨k2, .inr ⟨y, B, ?_, ?_, ?_⟩⟩ <;> rw [k1]
    · rw [start_order es]
    · exact m.1
    · exact .start _ s q o _ fresh l y out' h.1.keys.1 hb ho held el es
  · exact kept h k.2.2 (by rw [k.2.1]) (by rw [k.2.1])

theorem runsOn_of (S : Prep.Safe) : RunsOn := by
  intro W aes A L
  refine ⟨fun share keys hs hk => spec_mono ((starts_holds W).2.1 share keys hs hk) fun r hr P e => ?_, fun P h => ?_⟩
  · subst e; exact ⟨hr.1, .inl hr.2.2.2.2.1⟩
  have R := fun b => rounds_holds W P b h.1
  have R0 := R (Slice.new U8)
  have G := fun A b => (signing_holds W).1 P A b h.1
  refine ⟨spec_mono R0.1 fun _ x => (failed x).2, spec_mono R0.2.1 fun P' x => ⟨x.2.2, .inl (by rw [x.1])⟩,
    spec_mono (G ⟨P.share.group.kid, P.share.group.kid, P.share.group.kid, P.share.group.kid⟩ (Slice.new U8)).2.1 fun P' x =>
      kept h x.2.2 (by rw [x.1]) (by rw [x.1]), fun sets => spec_mono ((starts_holds W).2.2 P sets) fun P' x => ?_, ?_, fun b => ⟨fun fresh => ?_, fun fresh => join_spec W h b fresh, fun Ap hA => ?_,
      fun y ⟨B, w, pr, re⟩ => ⟨fun dry => ?_, fun dry m1 m2 => ?_⟩⟩⟩
  · rw [x.1]; exact kept h ⟨h.1.share, h.1.keys, h.1.layer, h.1.limits, h.1.pool, h.1.work⟩ rfl rfl
  · rcases h.2 with n | ⟨y, B, w, pr, re⟩
    · refine spec_mono (R0.2.2.1 n).2.2 fun r e => ?_
      subst e
      exact ⟨nofun, fun ⟨y, ⟨B, w, _⟩, _⟩ => by rw [n] at w; cases w⟩
    · rw [(R0.2.2.2 B _ w).1]
      refine spec_mono (Prep.steps_holds W aes A L _ B y (Slice.new U8) h.1.share pr).1 fun r e => e.trans
        ⟨fun s => ⟨y, ⟨B, w, pr, re⟩, s⟩, fun ⟨y', ⟨B', w', pr', _⟩, s⟩ => ?_⟩
      rw [w] at w'
      obtain rfl : B = B' := by simp only [Option.some.injEq, party.Work.mk.injEq] at w'; exact w'.1
      obtain ⟨r1, e1, h1⟩ := spec_imp_exists (Prep.steps_holds W aes A L _ B y (Slice.new U8) h.1.share pr).1
      have h2 := (Prep.steps_holds W aes A L _ B y' (Slice.new U8) h.1.share pr').1
      rw [e1] at h2
      exact h1.1 (((spec_ok _).1 h2).2 s)
  · obtain ⟨⟨s, k⟩, es⟩ : ∃ y, salted P fresh = .ok y := by
      obtain ⟨s, es, -⟩ := spec_imp_exists (Refine.SeedEngine.Proof.drawSalt_spec P.keys P.share.group.kid fresh)
      obtain ⟨y, ey, -⟩ := spec_imp_exists (sealed_salt P.keys P.share.group.kid P.share.setup fresh)
      unfold salted; split
      exacts [⟨y, ey⟩, ⟨_, by rw [es, map_eq_pure_bind, bind_tc_ok]; rfl⟩]
    refine spec_mono ((joins_holds W P h.1).1 fresh b s k es) fun ⟨r, P'⟩ x => ?_
    change if _ then _ else if _ then _ else _ at x
    split at x
    · exact x.2 ▸ h
    split at x
    · exact x.2 ▸ h
    · cases s <;> exact kept h x.2.2.2 (by rw [x.2.1]) (by rw [x.2.1])
  · obtain ⟨⟨x, m⟩, e⟩ := Option.isSome_iff_exists.1 hA
    exact spec_mono ((G Ap b).2.2 x m e) fun ⟨r, P'⟩ k => kept h k.2.2.2 (by rw [k.2.1]) (by rw [k.2.1])
  · obtain ⟨e, he⟩ := halts (((S W aes A L).1 _ y b h.1.share re).2 _ h.1.keys.1) dry
    refine ⟨e, he, ?_⟩
    obtain ⟨⟨r, B'⟩, er, m⟩ := spec_imp_exists ((Prep.steps_holds W aes A L _ B y b h.1.share pr).2.1 _ e h.1.keys.1 he)
    refine spec_mono (((R b).2.2.2 B _ w).2.1 r B' er) fun ⟨r', P'⟩ ⟨e1, k⟩ => ?_
    subst e1
    change Matches _ r' e at m
    rcases r' with out | why <;> rcases e with why' | ⟨out', y'⟩ <;> simp only [Matches] at m
    · refine ⟨m.1, k.2, .inr ⟨y', B', ?_, ?_, ?_⟩⟩
      · rw [k.1, step_order he]
      · rw [k.1]; exact m.2
      · rw [k.1]; exact .step y _ b out' y' re h.1.keys.1 he
    · exact ⟨m, (failed k).2⟩
  · obtain ⟨e, he⟩ := halts ((S W aes A L).1 _ y b h.1.share re).1 dry
    refine ⟨e, he, ?_⟩
    obtain ⟨r, er, m⟩ := spec_imp_exists ((Prep.steps_holds W aes A L _ B y b h.1.share pr).2.2 e he)
    have V := ((R b).2.2.2 B _ w).2.2 r er
    rcases r with made | why <;> rcases e with why' | x <;> simp only [Matches] at m
    · refine spec_mono (V ((Prep.leaves_holds W).1 _ B y _ made x h.1.share pr he m) m1 m2) fun ⟨r', P'⟩ k => ?_
      simp only [uncurry'_pair, Except.bind, need, ← m.1] at k ⊢
      split at k
      · obtain ⟨rfl, e2, -, f⟩ := k
        have n : P'.work = none := by rw [e2]
        rw [if_pos ‹_›]
        exact ⟨trivial, n, f, .inl n⟩
      · obtain ⟨rfl, f⟩ := k
        rw [if_neg ‹_›]
        exact ⟨rfl, failed f⟩
    · refine spec_mono V fun ⟨r', P'⟩ ⟨e1, f⟩ => ?_
      subst e1
      exact ⟨m, failed f⟩

end Refine.NunatakCores.Proof.Joined
