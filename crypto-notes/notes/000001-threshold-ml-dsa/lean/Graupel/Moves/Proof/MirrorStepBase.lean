import Graupel.Adaptive.Whole.Proof.MirrorBatchBase
import Graupel.Moves.Proof.MirrorReal
import Graupel.Moves.Proof.MirrorVaultClean
/-! # Across resharing: one step of signing on both sides, at a machine with a share of a sharing of the key -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
export Graupel.Falls.Mirror (Plain put_self put_ne store_self store_ne Signing)
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle handle Grows)
variable {E : Evaluator} {L : Line} {kem : Kem}

/-! ## Inputs -/
section
variable {c : Core E L} {x₀ : Input' L kem}
theorem input_start {t} (h : action c x₀ = some (.sign (.start t))) : x₀ = .inl (.other (.inl (.inl t))) := by
  unfold action at h; split at h <;> (try split_ifs at h) <;> (try dsimp only at h) <;> (try split_ifs at h) <;> cases h
  · rfl
  · rename_i a _; exact (a _ rfl).elim
theorem input_inr {x} (h : action c x₀ = some (.sign x)) (n : (∀ t, x ≠ .start t) ∧ ∀ S r I m, x ≠ .sign S r I m) : x₀ = .inr (.inl x) := by
  unfold action at h; split at h <;> (try split_ifs at h) <;> (try dsimp only at h) <;> (try split_ifs at h) <;> cases h
  exacts [(n.1 _ rfl).elim, (n.2 _ _ _ _ rfl).elim, rfl]
theorem input_sign {S r I msg} (h : action c x₀ = some (.sign (.sign S r I msg))) :
    x₀ = .inl (.sign ⟨⟨c.table.pk, committee c.seat.1⟩, S.image (c.seat.1, ·), msg, .inl (.inr (r, I))⟩) := by
  unfold action at h; split at h <;> (try split_ifs at h with q) <;> (try dsimp only at h) <;> (try split_ifs at h) <;> cases h
  · rename_i S; rw [q.1, image_image, image_congr (f := _ ∘ _) (g := id) (fun s u => (Prod.ext (q.2 s u).symm rfl : (c.seat.1, s.2) = s)), image_id]
  · rename_i a; exact (a _ _ _ _ rfl).elim
end

namespace World
variable (G : World E L kem) (Γ : Ghost L) (s : Left G.F) (t : G.Right) (i : Seat L) (run : ℕ) (x₀ : Input' L kem) (z : Seed)
/-- The answers to the chores of the step, and the lists after it. -/
abbrev host := G.chore i (rolled t.h.log t.h.roll x₀).1 (t.h.marks.holds i)
abbrev hashed' := (G.after s i run x₀ z).2.g.trace.hashed
abbrev log' := (G.after s i run x₀ z).2.g.log
abbrev Mid' := G.Mid (Covered (G.log' s i run x₀ z)) (G.after s i run x₀ z).2.l (G.hashed' s i run x₀ z) (attempts (G.log' s i run x₀ z)) s.v
/-- The notes of an output of signing, and the log with this output. -/
abbrev noted (out : Output) := notes (L := L) (CT := kem.CT) (EK := kem.EK) s.g.log.pub.1.pk (.inl out)
abbrev added (out : Output) := s.g.log.add (.step i run x₀ (.inl out) (G.noted s out))
theorem added_sub (out) : s.g.log.events ⊆ (G.added s i run x₀ out).events := List.subset_cons_self ..
/-- The facts at the start of a step on the input x of signing, where p is the machine's state in front. -/
structure Begins (x : Input) (p : State E) : Prop extends G.Starts Γ s t i run x₀ z where
  (input : action (t.h.core i) x₀ = some (.sign x)) (held : (t.h.core i).held = some p) (holds : t.h.marks.holds i)
end World
/-- The steps that which names are simulated. -/
def Followed (which : ∀ {E : Evaluator}, Run E → Input → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) Γ s t i run x₀ z x p, G.Begins Γ s t i run x₀ z x p → which (p.run run) x →
    G.Ends Γ s t i run x₀ z
theorem thinned_of (a : Followed Signing) (b : Followed fun r x => ¬ Signing r x) : Thinned := fun E L kem G Γ s t i run x₀ z S ⟨⟨x, e⟩, u, v⟩ => by
  obtain ⟨p, u⟩ := Option.isSome_iff_exists.1 u
  have B : G.Begins Γ s t i run x₀ z x p := ⟨S, e, u, S.seat.1 ▸ v⟩
  exact (Classical.em _).elim (a E L kem G Γ s t i run x₀ z x p B) (b E L kem G Γ s t i run x₀ z x p B)
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {x₀ : Input' L kem} {z : Seed} {x : Input}
  {p : State E} {m' : Memory E L} {b' : Base L} {v' : Vault L kem}
theorem fill_put (w : Who L) (s : State E) (r X) : (G.fill w s).put r (G.fillRun w X) = G.fill w (s.put r X) := by
  simp only [fill, State.put]
  exact congrArg (State.mk _ · _) (funext fun r' => (apply_update (fun _ => G.fillRun w) ..).symm)
theorem fill_store (w : Who L) (s : State E) (d Y) : (G.fill w s).store d (G.fillBatch w d Y) = G.fill w (s.store d Y) := by
  simp only [fill, State.store]
  exact congrArg (State.mk _ _) (funext fun d' => (apply_update (fun d => Option.map (G.fillBatch w d)) s.batch d (some Y) d').symm)
theorem fill_run (w : Who L) (s : State E) (r) : (G.fill w s).run r = G.fillRun w (s.run r) := rfl
theorem fill_batch (w : Who L) (s : State E) (d) : (G.fill w s).batch d = (s.batch d).map (G.fillBatch w d) := rfl
theorem fill_sec (w : Who L) (s : State E) : (G.fill w s).secrets = G.sec w := rfl
theorem fill_alive (w : Who L) (s : State E) (rid) : (G.fill w s).Alive rid ↔ s.Alive rid := by
  simp only [State.Alive, fill]
  rcases s.batch rid with _ | _ | _ | _ <;> simp [fillBatch]
variable (S : G.Begins Γ s t i run x₀ z x p)
include S
theorem Begins.marks : s.g.marks.holds i := S.rel.alike.marks ▸ S.holds
theorem Begins.link : G.Link (t.who i p) s.g.log s.g.trace.hashed t.m p (t.h.notes.fixed i) := S.rel.signs.link i S.honest S.marks p S.held
theorem Begins.secrets : ∃ f, p.secrets = ⟨i.2, L.t i.1, L.n i.1, G.T, p.secrets.handle, f, 0⟩ := S.link.secrets
theorem Begins.id : p.secrets.id = i.2 := by obtain ⟨_, e⟩ := S.secrets; rw [e]
theorem Begins.left : (s.g.core i).held = some (G.fill (t.who i p) p) := by
  rw [S.core]; simp only [Right.core, S.holds, S.held, if_true, Option.map_some]
theorem Begins.named : t.m.held i = some p.secrets.handle := by rw [S.rel.deals.name, if_pos S.marks, S.left]; rfl
theorem Begins.own : (t.who i p).i ∉ s.v.fallen ∧ s.v.Inner ((s.v.origin (t.who i p).i).map (·.1)) :=
  ⟨fun c => S.honest ((S.sane.fallen i).1 c), by have := S.sane.holds i (by rw [S.left]; rfl); rwa [if_pos S.marks] at this⟩
/-- The step on the left. -/
theorem Begins.walk : let q := stepWith (G.fill (t.who i p) p) run x z; let r := eval (G.code s.v i) q
    ∃ tr v l, G.Walked s i q tr v l ∧ G.after s i run x₀ z = (.inl r.1, s.stepped i run x₀ z (.inl r.1)
      { knowing G.F (rolled s.g.log s.g.roll x₀).1 (s.g.core i) with held := some r.2 } tr v l) :=
  S.tools.walks _ _ _ G s i run x₀ x z _ (by rw [S.core]; exact S.input) S.left S.calm.1
theorem Begins.hashed_sub : s.g.trace.hashed ⊆ G.hashed' s i run x₀ z := by
  obtain ⟨_, _, _, w, e⟩ := S.walk
  rw [hashed', e]; exact w.hashed ▸ List.subset_append_right ..
theorem Begins.hashed {y} (u : y ∈ hashes (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z)) : .inl y ∈ G.hashed' s i run x₀ z := by
  obtain ⟨_, _, _, w, e⟩ := S.walk
  rw [hashed', e]; exact w.hashed ▸ List.mem_append_left _ (List.mem_map_of_mem u)
theorem Begins.used {j y} (u : .prf j y ∈ asked (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z)) :
    Used (G.after s i run x₀ z).2.l s.v i j y := by
  obtain ⟨_, _, _, w, e⟩ := S.walk
  rw [e]; exact w.used j y u
/-- A string on which the step begins a batch is new. -/
theorem Begins.fresh {y} (u : y ∈ begun (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z)) (j) : t.m.slot j y = none := by
  obtain ⟨_, _, _, w, e⟩ := S.walk
  have n := S.calm.1.2.1
  rw [e] at n
  exact Option.eq_none_iff_forall_ne_some.2 fun a c => List.disjoint_of_nodup_append (w.strings ▸ n) u (S.rel.signs.strings j y a c).1
theorem Begins.seated : Seated G (Covered (G.log' s i run x₀ z)) (G.after s i run x₀ z).2.l (G.hashed' s i run x₀ z) s.v i :=
  ⟨S.apart, S.calm.2, S.own.1, S.own.2, covered_after (S.sane.holder i S.marks).2⟩
theorem Begins.mid : G.Mid' s i run x₀ z t.h.vault t.m t.b := by
  have sub : s.l ⊆ (G.after s i run x₀ z).2.l := by obtain ⟨_, _, _, w, e⟩ := S.walk; rw [e]; exact w.sub
  have ev (y) (u : y ∈ s.v.log) := sub ((S.sane.events y).2 u)
  exact ⟨S.low S.hashed_sub, S.tie sub S.hashed_sub, S.rel.same.toTwin, S.rel.same.shown S.calm.2 ev, S.rel.same.covers,
    fun h k y u => ev _ (S.rel.same.back h k y u)⟩
theorem Begins.low' : G.Low (G.hashed' s i run x₀ z) (attempts (G.log' s i run x₀ z)) t.h.vault.claimed t.m t.b := S.mid.toLow
/-- The task of a batch that the machine begins. -/
theorem Begins.task {k : Task} (u : .inl (.task p.secrets.handle k) ∈ G.hashed' s i run x₀ z) :
    G.HasTask (G.hashed' s i run x₀ z) ((t.who i p).job k) := by
  obtain ⟨name, _, e, n⟩ := S.sane.share i _ S.left
  obtain rfl : p.secrets.handle = name := congrArg (·.handle) e
  rw [S.rel.alike.keys.2.1, S.rel.alike.keys.2.2] at n
  exact ⟨u, _, named_mono S.hashed_sub n⟩
/-- The coins of a batch that the machine began were noted. -/
theorem Begins.coins {y a} (e : t.m.slot i.2 y = some a) (c : a.t.c = i.1) (u k) : Done s.v t.h.vault i i.2 (.coins i.2 y u k) := by
  have := S.rel.signs.coins i.2 y a e; rw [c] at this; exact this S.honest u k
/-- The relation after a step, from what is new at the machine. -/
theorem Begins.ends {out : Output} {s' : State E} {g' : Notes E L}
    (runs : go (G.host t i x₀) (thin G.P i.1 p t.h.notes run x z) (t.h.vault, t.m, t.b) = ((out, s', g'), v', m', b'))
    (real : eval (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z) = (out, G.fill (t.who i p) s')) (same : s'.secrets = p.secrets)
    (mid : G.Mid' s i run x₀ z v' m' b') (base : b'.r = t.b.r ∧ b'.s = t.b.s) (grown : t.h.vault.log ⊆ v'.log)
    (done : Only' (G.code s.v i) (Done s.v v' i) (stepWith (G.fill (t.who i p) p) run x z))
    (tidy : Tidy m') (only : Only i t.m m') (fixed : ∀ j, j ≠ i → g'.fixed j = t.h.notes.fixed j)
    (tries : t.h.notes.tries ⊆ g'.tries ∧ ∀ (B : Fixed E L) a, B.t.c = i.1 → (m'.tries i.2 B a).fixed.isSome → (i.2, B, a) ∈ g'.tries)
    (views : t.h.notes.views ⊆ g'.views ∧ ∀ (B : Fixed E L) a, B.t.c = i.1 → ∀ W ∈ took m' i.2 B a, W ∈ g'.views)
    (next : m'.next = t.m.next ∨ ∃ k, x = .start k ∧ m'.next = t.m.next + k.extra + 1)
    (strings : ∀ y, (m'.slot i.2 y).isSome → (t.m.slot i.2 y).isSome ∨ y = z ∧ z ∈ begun (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z) ∧
      ∀ u k, Done s.v v' i i.2 (.coins i.2 z u k))
    (link : G.Link (t.who i p) (G.added s i run x₀ out) (G.hashed' s i run x₀ z) m' s' (g'.fixed i))
    (asked : ∀ (B : Fixed E L) a, B.t.c = i.1 → ∀ y ∈ (m'.tries i.2 B a).asked, y ∈ (t.m.tries i.2 B a).asked ∨
      (m'.tries i.2 B a).sent ∧ G.Began (G.added s i run x₀ out) i.2 run y.1 y.2)
    (closed : ∀ (B : Fixed E L) a, B.t.c = i.1 → ∀ v ∈ (m'.tries i.2 B a).closed, v ∈ (t.m.tries i.2 B a).closed ∨ ∀ y ∈ m'.live i.2 B a, ∃ msg,
      (m'.tries i.2 B a).asked = some (y.W, msg) ∧ G.Began s.g.log i.2 run y.W msg ∧
      (∃ u, .step i run (.inr (.inl (.openers y.o))) (.inl (.valueShares u)) [] ∈ s.g.log.events) ∧ x₀ = .inr (.inl (.values v.1)) ∧
      (∃ u, out = .responseShares u) ∧ (G.frees y v.2 → (i, run, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈
        entries G.F Tamper.Release.Opens s.g.κ s.g.core (.step i run x₀) (some (.inl out, G.noted s out)))) :
    G.Ends Γ s t i run x₀ z := by
  obtain ⟨tr, v, l, w, e⟩ := S.walk
  have r := S.rel; have a := r.alike
  rw [real] at e
  have right : G.beyond t i run x₀ z = (.inl out, t.stepped i run x₀ z (.inl out)
      { knowing G.F (rolled t.h.log t.h.roll x₀).1 (t.h.core i) with held := some s' } g' v' m' b') := by
    have : slim G.F (knowing G.F (rolled t.h.log t.h.roll x₀).1 (t.h.core i)) t.h.marks t.h.notes run x₀ z = (fun y => (.inl y.1,
        { knowing G.F (rolled t.h.log t.h.roll x₀).1 (t.h.core i) with held := some y.2.1 }, y.2.2)) <$> thin G.P i.1 p t.h.notes run x z := by
      unfold slim
      rw [show action (knowing G.F _ (t.h.core i)) x₀ = _ from S.input, show (knowing G.F _ (t.h.core i)).held = _ from S.held]
      simp only [knowing, S.seat.1, S.seat.2, S.holds, if_true]
    simp only [beyond, this, go_map]; erw [runs]
  have same' : G.trails Γ s i run x₀ z = Γ := by
    rw [trails, e]; simp only [Left.stepped, update_self]; exact after_fits (S.sane.stage i run)
  have sane := S.sane'; have ev := sane.events
  unfold Ends; unfold Mid' hashed' log' at *
  rw [same', right]; rw [e] at mid link ev ⊢
  have sub := G.added_sub s i run x₀ out
  have bad (j) : (G.added s i run x₀ out).Corrupt j ↔ _ := corrupt_step ..
  have hs : s.g.trace.hashed ⊆ tr.hashed := w.hashed ▸ List.subset_append_right ..
  have stage (j) : (update s.g.core i { knowing G.F (rolled s.g.log s.g.roll x₀).1 (s.g.core i) with held := some (G.fill (t.who i p) s') } j).runs =
      (s.g.core j).runs := by
    by_cases c : j = i
    · subst c; rw [update_self]; rfl
    · rw [update_of_ne c]
  have here {j} {B : Fixed E L} (c : (B.t.c, j) = i) : j = i.2 ∧ B.t.c = i.1 := ⟨congrArg Prod.snd c, congrArg Prod.fst c⟩
  refine ⟨rfl, S.alike fun _ => by rw [base.2], fun j n => ?_, ⟨twin_trans w.twin mid.twin, fun h k y u => ?_,
    fun h k y u => (ev _).1 (mid.backed h k y u)⟩, mid.tie, mid.toLow, tidy, only.falling.trans r.calm, S.under only.marked,
    ⟨?_, fun j y d u => ?_, fun j y d u n f k => ?_, fun j B c u => ?_, fun j B c W u => ?_, fun j n h q u => ?_,
      fun j B c y u => ?_, fun j B c v u y q => ?_⟩, ?_⟩
  · by_cases c : j = i
    · subst c
      simp only [Left.stepped, Right.stepped, Right.core, update_self, Marks.after, S.holds, if_true, Option.map_some, S.core, a.log, a.roll,
        base.2, Right.who, same, knowing]
    · simp only [Left.stepped, Right.stepped, Right.core, update_of_ne c, Marks.after, base.2, Right.who]
      exact r.core j (mt (bad j).2 n)
  · rcases w.only h k y u with q | ⟨j, y, q, c, rfl, rfl⟩
    exacts [mid.covers h k y q, done j y q h c]
  · have := r.signs.next
    rcases next with c | ⟨k, rfl, c⟩
    · exact (c ▸ this).trans (Nat.le_add_left ..)
    · obtain rfl := input_start S.input
      simp only [blocks, Left.stepped, Right.stepped, Log.add, List.map_cons, List.sum_cons] at this ⊢; omega
  · have old (d') (u' : t.m.slot j y = some d') : y ∈ tr.strings ∧ ∃ e ∈ update s.g.past i
        ((run, x₀, z, (rolled s.g.log s.g.roll x₀).1) :: s.g.past i) (d.t.c, j), e.2.2.1 = y := by
      obtain ⟨_, c, c', -⟩ := only.grows.slot j y d' u'
      cases c.symm.trans u
      obtain ⟨a1, f, a2, a3⟩ := r.signs.strings j y d' u'
      refine ⟨w.strings ▸ List.mem_append_right _ a1, f, ?_, a3⟩
      rw [c']
      by_cases q : (d'.t.c, j) = i
      · rw [q, update_self]; exact List.mem_cons_of_mem _ (q ▸ a2)
      · rwa [update_of_ne q]
    by_cases c : (d.t.c, j) = i
    · obtain rfl : j = i.2 := congrArg Prod.snd c
      rcases strings y (Option.isSome_of_mem u) with q | ⟨rfl, q, -⟩
      · exact (Option.isSome_iff_exists.1 q).elim old
      · exact ⟨w.strings ▸ List.mem_append_left _ q, _, by simp only [Left.stepped, c, update_self]; exact List.mem_cons_self, rfl⟩
    · exact old d ((only.slots j y d c).1 u)
  · refine Done.congr ?_ w.twin.fallen (congrFun w.twin.origin _) (by rw [show (Left.stepped _ _ _ _ _ _ _ _ v l).v = v from rfl, w.twin.ring])
    have old (d') (u' : t.m.slot j y = some d') : Done s.v v' (d.t.c, j) j (.coins j y f k) := by
      obtain ⟨_, c, c', -⟩ := only.grows.slot j y d' u'
      cases c.symm.trans u
      exact c' ▸ (r.signs.coins j y d' u' (c' ▸ mt (bad _).2 n) f k).mono grown
    by_cases c : (d.t.c, j) = i
    · obtain rfl : j = i.2 := congrArg Prod.snd c
      rcases strings y (Option.isSome_of_mem u) with q | ⟨rfl, -, q⟩
      · exact (Option.isSome_iff_exists.1 q).elim old
      · exact c ▸ q f k
    · exact old d ((only.slots j y d c).1 u)
  · by_cases q : (B.t.c, j) = i
    · obtain ⟨rfl, d⟩ := here q; exact tries.2 B c d u
    · exact tries.1 (r.signs.tries j B c ((only.rest j B q).2 ▸ u))
  · by_cases q : (B.t.c, j) = i
    · obtain ⟨rfl, d⟩ := here q; exact views.2 B c d W u
    · exact views.1 (r.signs.views j B c W (by rw [took, ← (only.rest j B q).2]; exact u))
  · by_cases c : j = i
    · subst c
      simp only [Right.stepped, update_self, Option.mem_def, Option.some.injEq] at u
      subst u
      simpa only [Left.stepped, Right.stepped, Right.who, same, base.2, update_self] using link
    · simp only [Right.stepped, update_of_ne c] at u
      have := (r.signs.link j (mt (bad j).2 n) h q u).frame sub hs only.grows
        (fun y d f => (only.slots _ y d fun g => c ((Prod.ext f rfl : (d.t.c, j.2) = j).symm.trans g)).2)
        (fun B f => only.rest _ B fun g => c ((Prod.ext f rfl : (B.t.c, j.2) = j).symm.trans g)) (b'.s.share j)
      exact fixed j c ▸ this
  · have old (u : y ∈ (t.m.tries j B c).asked) :=
      (r.signs.logged.asked j B c y u).imp (only.grows.tries ..).sent (Exists.imp fun _ e => e.mono sub)
    by_cases q : (B.t.c, j) = i
    · obtain ⟨rfl, d⟩ := here q; exact (asked B c d y u).elim old fun e => ⟨e.1, run, e.2⟩
    · exact old ((only.rest j B q).2 ▸ u)
  · have old (u : v ∈ (t.m.tries j B c).closed) := r.signs.logged.old r.low.good only.grows sub (List.subset_append_right (entries G.F
      Tamper.Release.Opens s.g.κ s.g.core (.step i run x₀) (some (.inl out, G.noted s out))) _) u q
    by_cases d : (B.t.c, j) = i
    · obtain ⟨rfl, d'⟩ := here d
      refine (closed B c d' v u).elim old fun e => ?_
      obtain ⟨msg, e1, e2, ⟨x1, e3⟩, rfl, ⟨x2, rfl⟩, e5⟩ := e y q
      rw [d]
      exact ⟨run, msg, e1, e2.mono sub, ⟨x1, sub e3⟩, ⟨x2, List.mem_cons_self⟩, fun f => List.mem_append_left _ (e5 f)⟩
    · exact old ((only.rest j B d).2 ▸ u)
  · have d := r.deals
    refine ⟨base.1 ▸ d.runs, base.1 ▸ d.all, base.1 ▸ d.lists, base.1 ▸ d.held, fun j => ?_, ?_, ?_, ?_, fun rid y u k q => ?_,
      fun j n o rid view f k u => ?_⟩
    · refine (congrFun only.held j).trans ((d.name j).trans ?_)
      by_cases c : j = i
      · subst c; simp only [Left.stepped, update_self, Marks.after, S.left]; rfl
      · simp only [Left.stepped, update_of_ne c, Marks.after]
    · simpa only [Left.stepped, Right.stepped, stage, base.1] using d.dealt
    · simpa only [Left.stepped, Right.stepped, stage, base.1] using d.added
    · simpa only [Left.stepped, Right.stepped, stage, base.1, Marks.after] using d.adds
    · obtain ⟨c, a1, a2, a3⟩ := d.weights rid y (base.1 ▸ u) k q
      exact ⟨c, hs a1, a2, fun k a b => a3 k a (mt (bad _).2 b)⟩
    · obtain ⟨c, a1, a2⟩ := d.weighed j n o rid view f k (stage j ▸ u)
      exact ⟨c, hs a1, a2⟩
end World
end Graupel.Reshare.Moves.Mirror
