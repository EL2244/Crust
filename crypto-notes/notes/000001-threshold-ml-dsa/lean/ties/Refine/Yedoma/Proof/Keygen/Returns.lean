import Refine.Yedoma.Proof.Keygen.ReturnsWork
import Refine.Yedoma.Proof.Key.Pure
import Refine.Yedoma.Proof.Key.Salt
/-! # Key generation returns on all bytes -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Deal Play
open Refine.SeedEngine (Either digest)
open Common (q Bytes)
variable [X : Engine] {E : Sight} {x : Seen} {h : Holder}

theorem work_stays (D : DealPlayed) (S : Serves E) (H : h.layout.Laid h.profile x.net) (hx : x.stage = .ready) (me : x.me = h.me)
    (N : h.Noted x.done) : Stays E x h.work fun a => h.Like a.2 ∧ (a.1 = .ok () → a.2.Noted (x.done + 1)) := by
  obtain ⟨len, s1, s2, -⟩ := H.count
  have t := H.last.1
  have ⟨n1, n2, n3, n4⟩ := N
  have same (k1 : x.done ≠ 2) (k2 : x.done ≠ h.layout.tops) (k3 : x.done ≠ h.layout.tops + 1) : h.Noted (x.done + 1) := by
    exact ⟨(if_congr (by omega) rfl rfl).mp n1, (if_congr (by omega) rfl rfl).mp n2,
      (congrArg (Residues q · _) (if_congr (by split <;> omega) rfl rfl)).mp n3, (congrArg (Residues 1021 · _) (if_congr (by omega) rfl rfl)).mp n4⟩
  refine (Stays.read fun r hr => (S.state r x hr).2.2.2.2.2.2.2.2.1).bind ?_
  rintro _ rfl
  dsimp only
  split
  · rename_i z
    refine (Stays.gives (me ▸ (D E S _ x H.dealing.2.1 (by simp [hx])).2.1 false 1 [] H.dealing.2.2.1 ⟨hx, z.le⟩ nofun)).bind
      fun _ _ => .pure ⟨rfl, fun _ => same (by omega) (by omega) (by omega)⟩
  split
  · rename_i z
    rw [if_neg (by omega)] at n1 n2
    refine (Stays.foldlM (fun i (o : Except _ (List (List ℕ))) => ∀ l ∈ o.toOption,
      List.Forall₂ (fun l (y : Slot) => Residues q y.short.count l) l (h.layout.slots.take i)) (by rintro _ ⟨⟩; simp [n1]) ?_).bind
      fun o ho => .pure ⟨rfl, ?_⟩
    · rintro i hi (e | drawn) ho
      · exact .pure nofun
      · have f := ho drawn rfl
        refine (Stays.need (by rw [f.length_eq]; simp [lanes]; omega)).bind fun _ _ =>
          .map ((candidates_stays D S H hx z (List.getElem_mem hi)).imp ?_)
        rintro (e | all) ha _ ⟨⟩
        exact forall_snoc hi f (ha all rfl)
    · cases o with
      | error e => nofun
      | ok l =>
        refine fun _ => ⟨?_, ?_, ?_, ?_⟩
        · rw [if_pos (by simp; omega)]; exact List.take_length (l := h.layout.slots) ▸ ho l rfl
        · rw [if_neg (by simp; omega)]; exact n2
        · exact (congrArg (Residues q · _) (if_congr (by dsimp only; split <;> omega) rfl rfl)).mp n3
        · exact (congrArg (Residues 1021 · _) (if_congr (by dsimp only; omega) rfl rfl)).mp n4
  split
  · rename_i z
    exact (absorb_stays D S H hx z me).bind fun _ _ => .pure ⟨rfl, fun _ => same (by omega) (by omega) (by omega)⟩
  split
  · rename_i z
    rw [if_pos (by omega)] at n1
    rw [if_neg (by omega)] at n2 n4
    rw [if_neg (by split <;> omega)] at n3
    refine (Stays.foldlM (Picked h) (a := (true, h)) ⟨rfl, rfl, rfl, fun _ => ⟨by simp [n2], by simpa using n3⟩⟩ ?_).bind ?_
    · rintro i hi ⟨_ | _, g⟩ hg
      · exact .pure ⟨hg.1, hg.2.1, hg.2.2.1, nofun⟩
      · simp only [List.length_zipIdx] at hi
        simpa using pick_stays S H hx z n1 hi hg
    · rintro ⟨good, g⟩ ⟨like, -, e2, k⟩
      simp only [List.length_zipIdx, List.take_length] at like e2 k
      refine .pure ⟨by rw [like]; rfl, fun ok => ?_⟩
      obtain ⟨k1, k2⟩ := k (by cases good <;> simp_all)
      have l1 : g.layout = h.layout := by rw [like]
      have l2 : g.profile = h.profile := by rw [like]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [l1, l2]
      · rw [if_neg (by omega)]; trivial
      · rw [if_pos (by omega)]; exact k1
      · rw [len, Nat.mul_div_cancel _ s1] at k2
        convert k2 using 1; split <;> split <;> first | rfl | omega
      · rw [if_neg (by omega), e2]; exact n4
  split
  · rename_i z
    rw [if_neg (by omega)] at n1 n4
    rw [if_pos (by omega)] at n2
    refine .map ((Stays.foldlM (Pointed h) (a := h) ⟨rfl, rfl, rfl, ?_, by simpa using n4⟩ ?_).imp ?_)
    · convert n3 using 1; split <;> split <;> first | rfl | omega | simp
    · intro i hi g hg
      simp only [List.length_zipIdx] at hi
      simpa using points_stays D S H hx z n2 hi hg
    · rintro g ⟨like, e1, e2, k1, k2⟩
      simp only [List.length_zipIdx, len, Nat.mul_div_cancel _ s1, ite_self] at k1 k2
      have l1 : g.layout = h.layout := by rw [like]
      have l2 : g.profile = h.profile := by rw [like]
      refine ⟨like, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [l1, l2]
      · rw [if_neg (by omega), e1, n1]
      · rw [if_pos (by omega), e2]; exact n2
      · rw [if_pos (by split <;> omega)]; exact k1
      · convert k2 using 1; split <;> split <;> first | rfl | omega
  split
  · rename_i z
    rw [if_pos (by split <;> omega)] at n3
    exact .map ((side_stays S H hx z n3).imp fun _ _ => ⟨rfl, fun _ => same (by omega) (by omega) (by omega)⟩)
  · exact .pure ⟨rfl, fun _ => same ‹_› ‹_› ‹_›⟩

omit X in
theorem seed_length {words : List U64} (h : words.length = 4) : (seed words).length = 32 := by
  match words, h with | [a, b, c, d], _ => simp [seed]
theorem _root_.Refine.Yedoma.Stays.formed {s : Share} {k last} (f : s.Formed) (m : s.Matches k) (e : last = SeedEngine.Seal.delta k) :
    Stays E x (do need s.Formed; pure (.ok (s.bind .Run last)) : Plays (Except seed_engine.Abort Share)) fun o =>
      ∀ s ∈ o.toOption, s.Formed ∧ s.Fits k ∧ s.origin = .Run :=
  (Stays.need f).bind fun _ _ => .pure fun y ey => by
    obtain rfl := Option.some.inj ey
    exact ⟨f, e ▸ Share.bind_fits _ m, rfl⟩
theorem share_stays (S : Serves E) {k} (F : Either k ∧ h.profile.Kind k) (e : h.setup = SeedEngine.Seal.delta k ∧ h.me = k.me.val ∧ h.terms = k.terms) (t : x.net.terms = k.terms)
    (H : h.layout.Laid h.profile x.net) (hx : x.stage ≠ .joined) (hd : x.net.last ≤ x.done) (N : h.Noted (x.done + 1)) (last) :
    Stays E x (h.share last) fun o => ∀ s ∈ o.toOption, s.Formed ∧ s.Fits k ∧ s.origin = .Run := by
  obtain ⟨len, s1, s2, sum⟩ := H.count
  have ⟨t1, t2, t3, t4⟩ := H.last
  have ⟨_, _, n3, n4⟩ := N
  rw [if_pos (by split <;> omega)] at n3
  have l64 : h.setup.length = 64 := e.1 ▸ SeedEngine.Proof.Sealed.delta_length k
  refine stays_opened S hx t4 (by omega) fun v hv => stays_words S hx t3 (by omega) fun words hw => ?_
  refine (Stays.need ⟨hw.ge, hv.1, l64, by rw [n4.1]; split <;> decide⟩).bind fun _ _ => ?_
  dsimp only
  split
  · rename_i ex
    refine (Stays.mapM (fun _ l => Residues 1021 2816 l) fun r hr => ?_).bind fun short hs => ?_
    · simp only [List.getElem_range, List.length_range] at hr ⊢
      by_cases two : 1 < h.profile.slots
      · rw [if_neg (by omega)] at n4
        have all (y) (m : y ∈ h.layout.slots) := (if_pos two).mp (H.slots.2 y m).2.again
        have map : h.layout.slots.filterMap (·.inShort) = h.layout.slots.map (·.inShort.getD default) := by
          rw [← List.filterMap_eq_map]
          exact List.filterMap_congr fun y m => by obtain ⟨-, -, b, eb, -⟩ := all y m; simp [Option.mem_def.1 eb]
        rw [map]
        refine (Stays.mapM (fun i l => ∀ hi : i < h.layout.slots.length, Residues 1021 h.layout.slots[i].count l) fun i hi => ?_).bind
          fun m hm => .pure ?_
        · simp only [List.length_map] at hi
          obtain ⟨-, -, b, eb, -, -, -, lb, nb⟩ := all _ (List.getElem_mem hi)
          simp only [List.getElem_map, Option.mem_def.1 eb, Option.getD_some]
          refine (Stays.entry (by omega)).bind ?_
          rintro _ rfl
          exact (stays_residues S hx (nb _ (List.getElem_mem _)) (.inr rfl) (.inr ⟨by omega, rfl⟩)).imp fun _ a _ => a
        · simp only [List.length_map] at hm
          have (i) (hi : i ≤ m.length) : Residues 1021 (2816 * i / h.profile.slots) (m.take i).flatten := by
            induction i with
            | zero => simp [Residues]
            | succ i ih =>
              rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append, ← sum i (by omega)]
              exact Residues.append (ih (by omega)) (by simpa using hm.2 i (by omega) (by omega))
          have := Residues.append n4 (this _ le_rfl)
          rwa [List.take_length, hm.1, len, Nat.mul_div_cancel _ s1] at this
      · rw [if_pos (by omega)] at n4
        have : h.layout.slots.filterMap (·.inShort) = [] := List.filterMap_eq_nil_iff.2 fun y m =>
          ((if_neg two).mp (H.slots.2 y m).2.again).2
        rw [this]
        exact (Stays.pure (a := []) (P := (· = [])) rfl).bind fun _ e => .pure (by simpa [e] using n4)
    · have fits := t ▸ H.profile.2.1
      refine Stays.formed ⟨⟨H.profile.1, seed_length hw, hv, ex⟩, e.2.1 ▸ fits.2.1 ▸ F.1.fit.me, n3, by simpa [len] using hs.1, fun l m => ?_⟩
        ⟨fits, by rw [← e.2.2], e.2.1.symm, F.2⟩ e.1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      exact hs.2 i hi
  · exact .pure nofun
/-- A holder with no run and no plan is sound. -/
theorem sound_stop {k} {g : Holder} (H : h.Sound E k) (e : g.profile = h.profile ∧ g.terms = h.terms ∧ g.setup = h.setup ∧ g.me = h.me ∧
    g.layout = h.layout ∧ g.waiting = none) : g.stop.Sound E k := by
  obtain ⟨F, a, b, c, n, t, L, -⟩ := H
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  exact ⟨⟨F.1, e1 ▸ F.2⟩, e3.trans a, e4.trans b, e2.trans c, n, ⟨t.1, e1 ▸ t.2⟩, by simpa [Holder.stop, e1, e5] using L, by simp [Holder.stop, e6], by simp [Holder.stop]⟩

theorem round_returns (D : DealPlayed) (S : Serves E) {k k'} (H : h.Sound E k) (F' : Either k') (w : h.waiting = none) (b) :
    ∃ a ∈ h.round k' b, (if a.1.toOption = none then a.2.stop else a.2).Sound E k := by
  have stop := sound_stop H ⟨rfl, rfl, rfl, rfl, rfl, w⟩
  obtain ⟨F, e1, e2, e3, n, t, L, -, R⟩ := id H
  unfold Holder.round
  cases er : h.run with
  | none => exact ⟨_, rfl, stop⟩
  | some r =>
    obtain ⟨x, hr, rfl, me, -, -, j, N⟩ := R r er
    obtain ⟨o, r', e, k1⟩ := S.take x k' b F' r hr
    cases o with
    | error a => exact ⟨(.error a, h), by simp [e], stop⟩
    | ok a =>
      obtain ⟨y, hy, s, ny, my, Ny⟩ : ∃ y, E.Runs r' y ∧ y.stage = .ready ∧ y.net = x.net ∧ y.me = x.me ∧ h.Noted y.done := by
        rcases k1 rfl with ⟨s, k⟩ | ⟨s, k⟩
        · exact ⟨_, k, rfl, rfl, rfl, by simpa [s, j s] using N⟩
        · exact ⟨_, k, rfl, rfl, rfl, by simpa [s] using N⟩
      obtain ⟨⟨o, g⟩, r'', e', ⟨like, Ng⟩, hr''⟩ := work_stays (h := { h with run := none }) D S (ny ▸ L) s (my.trans me) ⟨Ny.1, Ny.2, Ny.3, Ny.4⟩ r' hy
      have stop' := sound_stop (g := g) H (by rw [show g = _ from like]; exact ⟨rfl, rfl, rfl, rfl, rfl, w⟩)
      cases o with
      | error a => exact ⟨(.error a, g), by simp [e, e'], stop'⟩
      | ok a =>
        obtain ⟨o, r3, e'', k3⟩ := S.send y k' F' r'' hr''
        refine ⟨(o, { g with run := some r3 }), by simp [e, e', e''], ?_⟩
        split
        · exact stop'
        · rename_i ok
          have N' := Ng rfl
          rw [show g = _ from like] at N' ⊢
          refine ⟨F, e1, e2, e3, _, t, L, by simp [w], ?_⟩
          rintro _ ⟨⟩
          refine ⟨_, (k3 ok).2, ny, my.trans me, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> split <;> first | exact ⟨N'.1, N'.2, N'.3, N'.4⟩ | simp

theorem join_returns (S : Starts E) {k k' s P} (H : h.Sound E k) (F' : Either k') (me : k'.me = k.me) (w : h.waiting = some (s, P)) (b) :
    ∃ a ∈ Holder.join { h with waiting := none } k' s P b, (if a.1.toOption = none then a.2.stop else a.2).Sound E k := by
  have stop := sound_stop (g := { h with waiting := none }) H ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨F, e1, e2, e3, n, t, L, W, -⟩ := id H
  obtain ⟨-, N, batch, R, plan⟩ := W _ w
  unfold Holder.join
  split
  · exact ⟨_, rfl, stop⟩
  split
  · rename_i r _ body
    obtain ⟨o, e, k1⟩ := S.start k' s r [] P n R F' (by simp [body]) (by decide) plan batch L.profile.2.2
    refine ⟨_, by rw [Option.mem_def.1 e]; rfl, ?_⟩
    cases o with
    | error a => exact stop
    | ok a =>
      refine ⟨F, e1, e2, e3, n, t, L, nofun, ?_⟩
      rintro _ ⟨⟩
      exact ⟨_, k1 a rfl, rfl, (congrArg (·.val) me).trans e2.symm, nofun, nofun, fun _ => rfl, N.1, N.2, N.3, N.4⟩
  · exact ⟨_, rfl, stop⟩

theorem step_returns (D : DealPlayed) (S : Starts E) {k k'} (H : h.Sound E k) (F : Either k')
    (hk : k'.me = k.me ∨ SeedEngine.Seal.delta k' ≠ SeedEngine.Seal.delta k) (b) :
    ∃ a ∈ h.step k' b, a.2.Sound E k := by
  suffices ∃ a ∈ (if SeedEngine.Seal.delta k' ≠ h.setup then some (.error .Order, { h with waiting := none }) else h.waiting.elim
      (Holder.round { h with waiting := none } k' b) fun w => Holder.join { h with waiting := none } k' w.1 w.2 (bytes b.val)),
      (if a.1.toOption = none then a.2.stop else a.2).Sound E k by
    obtain ⟨a, e, s⟩ := this
    exact ⟨_, by unfold Holder.step; dsimp only; rw [Option.mem_def.1 e]; rfl, s⟩
  split
  · exact ⟨_, rfl, sound_stop H ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rename_i same
    have me := hk.resolve_right (H.2.1 ▸ same)
    cases w : h.waiting with
    | none => exact round_returns D S (h := { h with waiting := none }) (by rw [← w]; exact H) F rfl b
    | some w' => exact join_returns S H F me w _

theorem finish_returns (S : Serves E) {k} (H : h.Sound E k) (b) : ∃ o ∈ h.finish b, ∀ s ∈ o.toOption, s.Formed ∧ s.Fits k ∧ s.origin = .Run := by
  obtain ⟨F, e1, e2, e3, n, t, L, -, R⟩ := H
  unfold Holder.finish
  cases er : h.run with
  | none => exact ⟨_, rfl, nofun⟩
  | some r =>
    obtain ⟨x, hr, rfl, me, -, -, -, N⟩ := R r er
    obtain ⟨o, r', e, k1⟩ := S.finish x b r hr
    cases o with
    | error a => exact ⟨.error a, by simp [e], nofun⟩
    | ok last =>
      obtain ⟨s, hr'⟩ := k1 nofun
      have st := S.state _ _ hr'
      obtain ⟨o, r'', e', ho, -⟩ := share_stays (x := { x with stage := .passed }) S F ⟨e1, e2, e3⟩ t.1 L nofun
        (st.2.1.trans (st.2.2.2.2.1 rfl).ge) (by simpa [s] using N) last r' hr'
      exact ⟨o, by simp [e, e'], ho⟩

theorem host_returns (T : Passes E) {h : Host} (H : h.Sound E) (m) : ∃ a ∈ h.round m, a.2.Sound E := by
  obtain ⟨n, R, g, H1, H2⟩ := id H
  unfold Host.round
  split
  · rename_i c ec
    obtain ⟨k, hc⟩ := H2 c ec
    obtain ⟨o, c', e, k1⟩ := T.round c n R k m hc
    refine ⟨_, by rw [e]; rfl, n, R, g, H1, fun d ed => ?_⟩
    cases o with
    | error a => cases ed
    | ok l => cases ed; exact ⟨_, (k1 l rfl).2.2⟩
  · exact ⟨_, rfl, H⟩
  · rename_i P er eP
    have hP := H1 P eP
    dsimp only
    split
    · exact ⟨_, rfl, n, R, g, nofun, H2⟩
    split
    · exact ⟨_, rfl, n, R, g, nofun, H2⟩
    · obtain ⟨c, e, hc⟩ := (T.new P n R _ hP).1
      exact ⟨_, by rw [Option.mem_def.1 e]; rfl, n, R, g, fun _ k => (by cases k), by rintro _ ⟨⟩; exact ⟨0, hc⟩⟩

/-- A holder that waits for its request is sound. -/
theorem begin_sound {p k s a V} (F : Either k) (K : p.Kind k) (h : ∃ n R, E.Plans a.1 n R ∧ n.terms = k.terms ∧ a.2.Laid p n ∧ a.2.Valued n V ∧
    n.parties.preparers = word32 (2 ^ p.n - 1) ∧ n.run = false ∧ n.guards = p.guarding (word32 (2 ^ p.n - 1))) : (Holder.begin p k s a).1.Sound E k := by
  obtain ⟨n, R, plan, t, laid, -, -, batch, g⟩ := h
  refine ⟨⟨F, K⟩, rfl, rfl, rfl, n, ⟨t, g⟩, laid, ?_, fun _ e => by cases e⟩
  rintro _ ⟨⟩
  exact ⟨rfl, ⟨by simp [Holder.begin], by simp [Holder.begin], by simp [Holder.begin, Residues], by simp [Holder.begin, Residues]⟩, batch, R, plan⟩
omit X in
theorem keygen_returns (P : ProgramReturns) (D : DealPlayed) : KeygenReturns := fun E L => by
  have V : Values := ⟨0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨fun p k dealer kems fresh F => ⟨?_, ?_⟩, fun h k H => ⟨?_, fun b => ⟨fun k' F hk => step_returns D L.serves H F hk b, finish_returns L.serves H b⟩⟩,
    fun p t setup => ?_, fun h m H => host_returns L.passes H m⟩
  · by_cases from' : p.Sealed ∨ k.«seal».isSome ∨ ¬ Recorded k dealer kems
    · exact ⟨.error .Order, by unfold Holder.new; rw [if_pos from']; rfl, fun _ e => nomatch e⟩
    obtain ⟨o, e, ho⟩ := P E V L p k.terms
    refine ⟨_, by unfold Holder.new; rw [if_neg from', Option.mem_def.1 e]; rfl, ?_⟩
    cases o with
    | error a => exact fun _ e => nomatch e
    | ok a =>
      rintro _ ⟨⟩
      exact begin_sound F (iff_of_false (fun x => from' (.inl x)) fun x => from' (.inr (.inl x))) (ho a rfl)
  · by_cases from' : ¬ p.Sealed ∨ k.«seal».isNone ∨ ¬ Recorded k dealer kems
    · exact ⟨(.error .Order, k), by unfold Holder.sealed; rw [if_pos from']; rfl, F, rfl, rfl, fun _ e => nomatch e⟩
    obtain ⟨o, e, ho⟩ := P E V L p k.terms
    refine ⟨_, by unfold Holder.sealed; rw [if_neg from', Option.mem_def.1 e]; rfl, ?_⟩
    simp only [not_or, not_not] at from'
    dsimp only
    split
    · next a s es =>
      obtain ⟨k1, k2, k3, -⟩ := sealedSalt_keeps (x := s.1) (k' := s.2) es
      refine ⟨k1 F, k2, k3, ?_⟩
      rintro _ ⟨⟩
      exact begin_sound F (iff_of_true from'.1 (by simpa [Option.isSome_iff_ne_none] using from'.2.1)) (ho a rfl)
    · exact ⟨F, rfl, rfl, fun _ e => nomatch e⟩
    · exact ⟨F, rfl, rfl, fun _ e => nomatch e⟩
  · unfold Holder.waits
    cases er : h.run with
    | none => nofun
    | some r =>
      obtain ⟨-, -, -, -, n, -, -, -, R⟩ := H
      obtain ⟨x, hr, -⟩ := R r er
      obtain ⟨a, e, -⟩ := (L.serves.state r x hr).2.2.2.2.2.2.2.2.2.2.1
      simp [e]
  · obtain ⟨o, e, ho⟩ := P E V L p t
    refine ⟨_, by unfold Host.new; rw [Option.mem_def.1 e]; rfl, ?_⟩
    cases o with
    | error a => nofun
    | ok a =>
      rintro _ ⟨⟩
      obtain ⟨n, R, plan, -, -, -, -, -, g⟩ := ho a rfl
      exact ⟨n, R, g, by rintro _ ⟨⟩; exact plan, nofun⟩

end Refine.Yedoma.Keygen
