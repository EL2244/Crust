import Refine.Gyre.Proof.ManyDecoder
import Refine.Gyre.Proof.ManyMirror
import Refine.Gyre.Proof.Members
import Refine.Gyre.Proof.Standard
import Gyre.Party.Many.Proof.More
/-! # The game with many records on the code is the game on the specification -/
noncomputable section
namespace Refine.Gyre.Many
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Common gyre Rust
open _root_.Gyre _root_.Gyre.Party.Many

/-- An identity whose keys and coins a Rust value holds. -/
def Held (me : Party.Identity) : Prop := ∃ x, identity x me.fresh = me
theorem formed {p} {c : Party.Committee} (h : Party.Many.Formed p c) : c.label.length = 32 ∧ c.origin.length = 64 ∧ c.parent.length = 64 := ⟨h.1, h.2.1, h.2.2.1⟩
variable [X : Ext] {O : Party.Oracles} {p : Engine.Setup}
/-- A valid task with counts of 64 bits is held by a Rust value. -/
theorem held_counts (hW : Words64) (m : Party.Task) (hv : m.Valid O)
    (h1 : m.who.label.length = 32 ∧ m.who.origin.length = 64 ∧ m.who.parent.length = 64)
    (h2 : ∀ c ∈ m.target, c.label.length = 32 ∧ c.origin.length = 64 ∧ c.parent.length = 64) (h3 : m.attempts < 2 ^ 64 ∧ m.atOnce < 2 ^ 64)
    (g : Option task.Sharing) (hg : Option.Rel SharingIs g m.sharing) : ∃ x, TaskIs x m ∧ x.sharing = g := by
  have word (n : ℕ) (h : n < 2 ^ 64) : ∃ x : Usize, x.val = n := ⟨Usize.ofNatCore n (by simpa [show System.Platform.numBits = 64 from hW] using h), by simp⟩
  obtain ⟨x, hx, e⟩ := held_task (O := O) { m with attempts := 1, atOnce := 1 } ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
    fun _ => ⟨le_rfl, by simp, le_rfl, by simp⟩⟩ h1 h2 (by simp) g hg
  obtain ⟨a, ea⟩ := word _ h3.1
  obtain ⟨w, ew⟩ := word _ h3.2
  exact ⟨{ x with attempts := a, at_once := w }, ⟨hx.kind, hx.who, hx.sharing, ea.symm, ew.symm, hx.wide, hx.target, hx.small⟩, e⟩
theorem code_join (hW : Words64) {R} (S : Simulates O R) {me : Party.Identity} (hm : Fits me) {c : Party.Committee} (job : Job) (wide : Bool) (i : ℕ) {link fresh : Bytes}
    {held : Option task.Share} {m : Party.Task} (em : m = job.task c wide (held.map (sharing ·.sharing))) (hc : Party.Many.Formed p c) (ht : ∀ d ∈ m.target, Party.Many.Formed p d)
    (hl : link.length = 64) (hf : fresh.length = 64) (hh : Sound held) (ho : ∀ s ∈ held.map share, s.link = link) :
    Party.join O me m i link (held.map share) fresh = ((code O).join me m i link held fresh).map (fun y => (y.1.2, y.2)) ∧
      ∀ y ∈ (code O).join me m i link held fresh, R true y.1.1 y.1.2 ∧ Party.Owns link y.1.2 ∧ y.1.2.Lists me := by
  simp only [code]
  by_cases hp : ∃ a : task.Identity × task.Task × U32 × Array U8 64#usize × Array U8 64#usize,
      identity a.1 [] = me ∧ TaskIs a.2.1 m ∧ a.2.2.1.val = i ∧ bytes a.2.2.2.1.val = link ∧ bytes a.2.2.2.2.val = fresh ∧
        a.2.1.sharing = m.sharing.bind fun _ => held.map (·.sharing)
  · obtain ⟨a, ea, h1, h2, h3, h4, h5, -⟩ := pick_some hp
    obtain ⟨r, er, hr⟩ := got_spec (S.join a.1 a.2.1 m a.2.2.1 a.2.2.2.1 held _ a.2.2.2.2 h2 hh.rel)
    rw [h1, h3, h4, h5, Party.joinOwn_eq ho] at hr
    rw [ea]
    generalize eq : Party.join O me m i link (held.map share) fresh = q at hr ⊢
    cases hr with
    | none => exact ⟨by simp [er], fun y e => by simp [er] at e; cases e⟩
    | some h => exact ⟨by simp [er, h.2], fun y e => by simp [er] at e; cases e; exact ⟨h.1, Party.owns_join eq, Party.lists_join eq⟩⟩
  · rw [pick, dif_neg hp]
    refine ⟨?_, fun y e => by simp at e; cases e⟩
    show _ = none
    unfold Party.join
    refine if_neg fun ⟨hv, hi, _⟩ => hp ?_
    obtain ⟨x, ex⟩ := hm
    obtain ⟨l, el⟩ := held_array 64#usize link hl
    obtain ⟨f, ef⟩ := held_array 64#usize fresh hf
    have hn : i < 2 ^ 32 := by
      have := hv.1.2.2.2.1
      simp only [Party.Committee.all, Party.upTo, List.mem_range'_1] at hi; omega
    obtain ⟨j, ej⟩ := held_u32 i hn
    obtain ⟨t, ht, hs⟩ := held_counts hW m hv (by subst em; cases job <;> exact formed hc) (fun d hd => formed (ht d hd))
      (by
        have := hv.2.2.2.2.2.2
        subst em; cases job
        case sign => simp only [Job.task, forall_const] at this ⊢; omega
        all_goals exact ⟨Fin.isLt _, Fin.isLt _⟩)
      (m.sharing.bind fun _ => held.map (·.sharing))
      (by subst em; cases job <;> cases held <;> first | exact .none | exact .some (hh _ rfl).sharing)
    exact ⟨(x, t, j, l, f), ex, ht, ej, el, ef, hs⟩
theorem code_receive (hW : Words64) (hA : Answers O) {me : Party.Identity} (hm : Held me) (hf : me.fresh.length = 64) {c next : Party.Committee}
    {old : Party.Sharing} {n : Unread} (wide : Bool) (i : ℕ) {link b : Bytes} {held : Option task.Share} {m : Party.Task}
    (em : m = (Job.reshare old.name next n).task c wide (some old)) (hc : Party.Many.Formed p c) (hn : Party.Many.Formed p next) (he : Ends old.rho) (hl : link.length = 64)
    (hb : b.length < 2 ^ 62) (hh : Sound held) :
    receive O decoder me m i link (held.map share) b = ((code O).receive me m i link held b).map (fun a => (share a.1, a.2)) ∧
      ∀ a, (code O).receive me m i link held b = .ok a → ShareIs a.1 (share a.1) := by
  simp only [code]
  by_cases hp : ∃ a : task.Identity × task.Task × U32 × Array U8 64#usize × Slice U8 × Array U8 64#usize,
      identity a.1 (bytes a.2.2.2.2.2.val) = me ∧ TaskIs a.2.1 m ∧ a.2.2.1.val = i ∧ bytes a.2.2.2.1.val = link ∧ bytes a.2.2.2.2.1.val = b
  · obtain ⟨a, ea, h1, h2, h3, h4, h5⟩ := pick_some hp
    obtain ⟨r, er, hr⟩ := got_spec (receives hW hA a.1 a.2.1 m a.2.2.1 a.2.2.2.1 held _ a.2.2.2.2.1 a.2.2.2.2.2 h2 hh.rel)
    rw [h1, h3, h4, h5] at hr
    simp only [ea, Option.bind_eq_bind, Option.bind_some, er, Option.pure_def, Option.getD_some]
    generalize receive O decoder me m i link (held.map share) b = q at hr ⊢
    cases r <;> cases q <;> try exact hr.elim
    · exact ⟨congrArg Except.ok (Prod.ext (share_eq hr.1).symm hr.2.symm), fun y e => by cases e; exact (share_eq hr.1).symm ▸ hr.1⟩
    · exact ⟨congrArg Except.error (Eq.symm hr), nofun⟩
  · rw [pick, dif_neg hp]
    refine ⟨?_, nofun⟩
    show _ = Except.error Party.Abort.notApproved
    have t1 : m.target = some next := em ▸ rfl
    have t2 : m.sharing = some old := em ▸ rfl
    suffices Party.gifts O me m i link (held.map share) b = .error .notApproved by rw [receive, this]; rfl
    rw [gifts_eq t1 t2]
    refine if_pos fun ⟨hv, hi, _⟩ => hp ?_
    obtain ⟨x, ex⟩ := hm
    obtain ⟨l, el⟩ := held_array 64#usize link hl
    obtain ⟨f, ef⟩ := held_array 64#usize me.fresh hf
    obtain ⟨s, es⟩ := held_slice b (by have := links_max hW; omega)
    obtain ⟨j, ej⟩ := held_u32 i (by
      have := hn.2.2.2.2.2.1
      simp only [Party.Committee.all, Party.upTo, List.mem_range'_1] at hi; omega)
    obtain ⟨k, hk⟩ := held_sharing old he (hv.2.2.2.2.1 next t1 old t2 ▸ hn.2.1)
    obtain ⟨t, ht, -⟩ := held_counts hW m hv (em ▸ formed hc) (fun d hd => by rw [t1] at hd; cases hd; exact formed hn) (by subst em; exact ⟨n.1.isLt, n.2.isLt⟩)
      (some k) (t2 ▸ .some hk)
    exact ⟨(x, t, j, l, s, f), by rwa [ef], ht, ej, el, es⟩
omit X in
theorem receive_link {dec me x j link held u y} (e : receive O dec me x j link held u = .ok y) : y.1.link = link := by
  unfold receive at e
  simp only [Bind.bind, Except.bind] at e
  repeat' split at e
  all_goals cases e
  rfl
theorem mirrors (hW : Words64) (hA : Answers O) : Mirrors p (code O) (machine O H E Ends decoder) (·.2) share
    (fun L me x => Inv O true x.1 x.2 ∧ Party.Owns L x.2 ∧ x.2.Lists me) (fun L h => ShareIs h (share h) ∧ (share h).link = L) Held := by
  have S := simulates hW hA
  have fits {me : Party.Identity} (h : Held me) (e : me.fresh = []) : Fits me := by rwa [Held, e] at h
  refine ⟨fun _ => rfl, fun _ => rfl, rfl, fun me c job wide i link held fresh => ?_, fun x me b hx hm e hb => ?_, fun x ctx m hx hb => ?_,
    fun x held hx hh => ?_, fun me c old next n wide i link held b => ?_⟩
  · exact fun hm e hc ht hl hf hh => code_join hW S (fits hm e) job wide i rfl hc ht hl hf (fun s hs => (hh s hs).1) fun s hs => by
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hs
      exact (hh a ha).2
  · obtain ⟨x', e1, r1⟩ := code_step S false hW (fits hm e) hx.1 hx.2.2 hb
    rw [show (code O).step x me b = _ from e1]; exact ⟨rfl, r1, hx.2.1.step _ _, hx.2.2.step _ _⟩
  · obtain ⟨x', e1, r1⟩ := code_approve S false hW hx.1 hb
    rw [show (code O).approve x ctx m = _ from e1]; exact ⟨rfl, r1, hx.2⟩
  · obtain ⟨r, x', e1, r1, e2, r2⟩ := code_take S false hx.1 fun s hs => (hh s hs).1
    rw [show (code O).take x held = _ from e1]
    exact ⟨Prod.ext e2.symm rfl, ⟨r1, (hx.2.1.take (held.map share)).1, hx.2.2.take (held.map share)⟩, fun a ha => ⟨r2 _ (Option.mem_map_of_mem _ ha),
      (hx.2.1.take (held.map share)).2 (share a.1, a.2) (e2 ▸ Option.mem_map_of_mem _ ha)⟩⟩
  · intro m hm hf hc hn he hl hb hh
    obtain ⟨e, k⟩ := code_receive hW hA hm hf wide i rfl hc hn he hl hb fun s hs => (hh s hs).1
    exact ⟨e, fun a ha => ⟨k a ha, receive_link (y := (share a.1, a.2)) (e.trans (congrArg _ ha))⟩⟩
omit X in
theorem played : Played := fun hW p κ K X wide NG N 𝒜 hs hA =>
  game_eq p κ K _ _ wide H E NG N 𝒜 Held (fun ids j v => held_identity (Party.Many.identity κ ids j v) (hs.short _).1 (hs.short _).2 (by simp [Party.Many.identity]))
    fun g => ⟨_, _, _, _, @mirrors (X g) _ p hW (hA g)⟩
omit X in
/-- The bounds on the specification hold on the code. -/
theorem unforgeable_of (h : Party.Many.Unforgeable) : Unforgeable := fun w p κ K X enc₀ 𝒜 NG N Q a F G L k x =>
  ⟨fun pre => (played w p κ K X false NG N 𝒜 k x).trans_le ((h p κ K _ _ _ _ enc₀ 𝒜 NG N Q a F G L).1 pre),
    fun pre => (played w p κ K X true NG N 𝒜 k x).trans_le ((h p κ K _ _ _ _ enc₀ 𝒜 NG N Q a F G L).2 pre)⟩
omit X in
theorem highBits_of (h : Party.Many.HighBits) : HighBits := fun w p κ K X enc₀ 𝒜 wide NG N Q a F G L n pre R k x ok =>
  have h := h p κ K _ _ _ _ enc₀ 𝒜 wide NG N Q a F G L n pre R ok
  ⟨(played w p κ K X wide NG N 𝒜 k x).trans_le h.1, h.2⟩
omit X in
theorem toStandard_of (hE : Expands) (hU : Party.Many.Unforgeable) : ToStandard := by
  intro w p κ K X enc₀ 𝒜 wide NG N Q a F G n pre R k x ok B
  have step g := Standard.toStandard (X := Fips204.real) (b := Mldsa.used) (by decide) pre R n N false (B g) (Party.Many.asks p κ K H E Ends enc₀ _ wide N _ g)
  refine ⟨(Party.Many.onBytes_le (E := E) _ 𝒜 fun rho t _ _ v => accepted_of hE rho t v).trans ((played w p κ K X wide NG N _ k x).trans_le
    ((hU.either ok).trans (add_le_add_left ?_ _))), fun g => (step g).2⟩
  have all := Finset.sum_le_sum fun g (_ : g ∈ Finset.range NG) =>
    (swap_euf H _ _ overrun (same_matrix hE) Mldsa.used.tries (B g)).trans (add_le_add_left (step g).1 _)
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at all
end Refine.Gyre.Many
