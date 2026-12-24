import ExactSeeds.Joined.Proof.CarriesRunSecondReady
import ExactSeeds.Joined.Proof.SignsLeft
/-! # The second run gives what the values fix, or the parties refuse it -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
open Classical Finset Function Common Setup TheRun
open Shares (Engine)
open Shares.Proof (Trial signedOnly)
open Shares.Proof.Trial (Ran)
open ExactSeeds.Proof (leaves_bind leaves_map)
open ExactSeeds.Proof.Runs (Scene output challenges_fixed)
open scoped ENNReal

namespace Second
variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {k' : ℕ} {a : Rho × Mat} {s : Pair} {hid known : G.Streams} {points : G.H → G.Wires}
  {x : (J a.2).Session} {z : (J a.2).Second} {rid g g' : (J a.2).E.Dg} {u : Left J h a} {v : Right J h a} {w : Held (rule J h)}

variable (x) in
/-- The first run, closed after three replies. -/
def Old (r : Protocol.Run Γ.N) : Prop := r.req = x.request ∧ r.view.length = 3
theorem not_release {r : RunReq Γ.N} {e view b} (l : view.length = 3) : step Γ r e view ≠ .release b := fun c => by
  obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := ExactSeeds.Proof.step_tail_release c
  simp at l
/-- Each signed message is that of the session. -/
theorem signed_msg (f : G.Fits C k') {st : (J a.2).State} (all : ∀ j, ∀ r ∈ (st.party j).mind.runs, r.req.msg = x.msg) {m}
    (c : st.Signed C m) : m = x.msg := by
  obtain ⟨r, rfl, sub, card, ran, -⟩ := c
  obtain ⟨j, hj, hc⟩ := ExactSeeds.Proof.exists_honest (Shares.Proof.card_le f)
    (show Γ.f < #r.S by have := f.profile.approvers; omega)
  obtain ⟨y, ⟨r', hr, rfl⟩, rfl⟩ := ran j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], hc⟩)
  exact all j r' hr

/-- At the end, the marks of the game on the engine are those of the ideal game. -/
theorem result_eq (RT : ResponseTrue) (S : Set J C a k') (F : x.Fits C 1) (R : Rel H C s u v)
    (same : ∀ j, ∀ b < (v.1.books j).length, v.1.number j b = b) (ne : g ≠ g')
    (tag : v.2.1.1.tag (0, 0) = ((J a.2).digest g, 0) ∧ v.2.1.1.tag (1, 0) = ((J a.2).digest g', 0))
    {st : Protocol.State Γ.N (Held (rule J h))} (marks : st.given = [] ∧ x.msg ∈ st.signed) {p}
    (ran : Ran (Y := trial J h H E 2 a s hid known points S.runs) x.repeated 1 st p v.2.1.2)
    (kept : Kept (Y := trial J h H E 2 a s hid known points S.runs) (Old x) x.repeated st.values v.2.1.2) :
    result H C a s p.1 u.1 = signedOnly x.msg (output (E := scene J h H C 2 a s) x.repeated st.values) := by
  have which j (r) (hr : r ∈ (u.1.party j).mind.runs) := kept.only j r (runs_eq R same j ▸ hr)
  have naming j (r) (hr : r ∈ (u.1.party j).mind.runs) : (u.1.party j).mem.naming r.req = v.2.1.1.naming r.req := by
    obtain ⟨h1, h2, -⟩ := (R.party j).usable.runs r hr
    rw [← naming_true R.tidy R.desks (R.party j) h1 h2, onRun_same (same j) fun y hy =>
      ((R.party j).minds.inside.2.2 r hr y hy).trans_eq (R.party j).books.length_eq]
  have one {j y} (c : u.1.Ran j (v.2.1.1.naming x.repeated) y) : y = x.repeated := by
    obtain ⟨⟨r, hr, rfl⟩, e⟩ := c
    refine (which j r hr).resolve_right fun ⟨_, d, _⟩ => ne ?_
    rw [naming j r hr, d] at e
    have := congrArg (·.attempts) e
    simpa [Engine.Mem.naming, Session.repeated, Session.request, F.attempts.1, tag.1, tag.2] using this
  have out : p.1 = output (E := scene J h H C 2 a s) x.repeated st.values := ran.out
  have given (y) : y ∈ v.2.1.2.given ↔ ∃ σ ∈ p.1, y = (x.msg, σ) :=
    (ran.given y).trans (or_iff_right (by rw [marks.1]; exact List.not_mem_nil))
  rw [← out]
  refine Prod.ext rfl (Prod.ext (Set.ext fun y => ⟨fun c => (given y).1 ?_, fun c => R.given y ((given y).2 c)⟩)
    (Set.ext fun m => ⟨signed_msg S.runs fun j r hr => ?_, fun c => R.signed m (c ▸ ran.settles.more marks.2)⟩))
  · obtain ⟨i, -, r, hr, c, b, xs, msg, ch, rel, all, sig⟩ := c
    have req : r.req = x.repeated := (which i r hr).resolve_right fun d => not_release d.2.2 rel
    rw [naming i r hr] at all
    rw [req] at msg ch rel all sig
    obtain rfl : (scene J h H C 2 a s).chal x.repeated r.view = c :=
      Prog.ret.inj ((challenges_fixed (E := scene J h H C 2 a s) x.repeated r.view).symm.trans ch)
    obtain ⟨_, _, _, _, _, _, _, -, -, -, lt, -⟩ := ExactSeeds.Proof.step_tail_release rel
    obtain ⟨xs', all', sum⟩ := (RT Γ G J h H E C 2 a s hid k' S u v R).2 x.repeated b
      ((scene J h H C 2 a s).chal x.repeated r.view b).2 lt F.sets.2.2.1 kept.started
    refine kept.given i r (runs_eq R same i ▸ hr) req y ?_
    rw [show (trial J h H E 2 a s hid known points S.runs).scene.stepAt x.repeated r.view = .release b from rel]
    refine List.mem_singleton.2 (Prod.ext msg.symm (sig.trans (congrArg _ (funext fun q => ?_))))
    refine (sum_congr rfl fun j hj => ?_).trans ((sum q).trans (by rw [kept.values]; rfl))
    rw [one (all j hj), one (all' j hj)]
  · rcases which j r hr with d | ⟨-, d, -⟩ <;> rw [d] <;> rfl

/-- If the attempt is ready at no online party, the coordinator gets no signature and nothing changes. -/
theorem second_refused (F : x.Fits C 1) (V : Γ.Valid) (T : Two x z rid g u.1) (p : PassedAt x 1 g' u.1) (ne : g ≠ g')
    (no : ∀ j ∈ x.O, (u.1.party j).mind.ready (1, 0) ≠ true) (pk streams) :
    Leaves (fun r => r.1 = none ∧ r.2 = u.1) ((x.secondRun H pk z g g').serve (host H C a s streams) u.1) := by
  rw [Session.secondRun, serve_map]
  refine leaves_map (P := fun r => r.1.1 = none ∧ r.2 = u.1) ?_ fun _ => id
  unfold runAt
  rw [serve_seq]
  refine leaves_bind (Shape.each_refused _ _ fun j => ?_) ?_
  · split_ifs with c
    swap
    · exact ⟨rfl, rfl⟩
    rw [serve_call]
    obtain ⟨B, B', o, o', e, -, -, ho, d, ho', d', -⟩ := two_books T p (F.sets.2.1 c)
    refine Shape.refuses fun q hq => ⟨(1, 0), ?_, no j c⟩
    rw [e, own_two F ne ho d ho' d' fun _ => ⟨rfl, rfl⟩] at hq
    cases hq
    exact List.mem_singleton_self _
  · rintro ⟨o, st'⟩ ⟨ho, rfl⟩
    have : x.O.Nonempty := card_pos.1 (by have := V.online; have := F.sets.2.2.1; omega)
    rw [if_pos (this.imp fun j hj => ⟨hj, ho j⟩)]
    exact ⟨rfl, rfl⟩
end Second

open Second Run in
theorem runSecond_of (h₁ : Steps) (h₂ : Stays) (RT : ResponseTrue) : RunSecond := by
  intro Γ G J h H E C _ a s hid k' S x z l e F _ _ rid g g' w u v R T c p L D gives hg
  have Z := numbered S.runs F R T p D
  by_cases good : gives
  swap
  · refine ((mean_ind_eq_zero _ _).2 fun r hr bad => bad.2 ?_).trans_le zero_le
    obtain ⟨e₁, e₂⟩ := Shape.left_leaves (second_refused (H := H) (s := s) F S.runs.profile T p Z.ne (fun j hj rdy => by
      obtain ⟨⟨B, hB, o, ho, gave⟩, -⟩ := ((R.party j).usable.items (1, 0)).2.2.2 rdy
      exact good ((hg j B hB o ho).1 gave)) _ _) r hr
    dsimp only at e₁ e₂
    rw [if_neg good, e₁, e₂]
    refine Prod.ext rfl (Prod.ext (Set.ext fun y => ⟨?_, by simp [signedOnly]⟩) (Set.ext fun m =>
      ⟨signed_msg S.runs fun j r hr => by rw [(c.runs j r hr).1]; rfl, fun d => R.signed m (d ▸ D.marked.2.2.2.1)⟩))
    rintro ⟨i, -, r, hr, _, _, _, -, -, rel, -⟩
    exact absurd rel (not_release (c.runs i r hr).2.2)
  simp only [if_pos good]
  obtain ⟨k, ⟨m, st⟩, tape, ⟨⟩⟩ := v
  let Y := trial J h H E 2 a s hid (streamsOf g' m) m.named S.runs
  let Post (o : Option Sig) (y : Ideal J h) : Prop := ∃ view, Ran (Y := Y) x.repeated 1 st (o, view) y.2 ∧ y.1.digest = m.digest ∧
    Kept (Y := Y) (Old x) x.repeated st.values y.2
  have couple := coupled_until (fun c u v r b => (h₁ Γ G J h H E C 2 a s hid k' S c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (h₂ Γ G J h H E C 2 a s hid k' S)
    (x.secondRun H (a, image a.2 s) z g g') R
  refine (couple _ (fun r => ind (¬ (r.2.1 = k ∧ Post r.1 r.2.2.1))) (fun _ => ind_le_one _) fun r r' rel =>
    ind_mono fun no yes => ?_).trans ?_
  · obtain ⟨e, R'⟩ := rel.resolve_left no.1
    obtain ⟨ek, view, ran, dig, kept⟩ := yes
    refine no.2 (e ▸ result_eq (p := (r'.1, view)) RT S F R' (ek ▸ Z.same) Z.ne ?_ ⟨D.marked.2.1, D.marked.2.2.2.1⟩ ran kept)
    simpa only [Engine.Mem.tag, dig, Nat.cast_zero] using Z.tag 0
  rw [one_mul, add_zero]
  refine (mean_lawWith_serve (below J h H E C 2 a s hid) (clerk (.plain H E)) _ k ((m, st), tape, ())
    fun r => ind (¬ (r.1.2 = k ∧ Post r.1.1 r.2.1))).symm.le.trans ?_
  have tags (y : Name) (hy : y ∈ x.repeated.attempts ++ x.repeated.gates) : (({ Engine.Mem.start G noRule with
      reqs := [x.y.r, { z.r with attempts := [((0, 0), (1, 0))] }]
      digest := fun b => some ((J a.2).digest (if b = 0 then g else g')) } : G.Mem noRule).tag y) = m.tag y := by
    obtain rfl | ⟨d, -⟩ := mem_repeated hy
    · exact (Z.tag 0).2.symm
    · obtain ⟨b, i⟩ := y
      obtain rfl : b = 0 := d
      exact (Z.tag i).1.symm
  rw [Session.secondRun, serve_map, serve_runAt (hid := hid) (known := streamsOf g' m) (points := m.named) (cap := 2) (d := m) S.runs
    x.repeated _ (apart F.lays) F.sets.2.2.2.1 ?_ (fun y => ?_) fun j hj => ?_, Functor.map_map, mean_lawWith_map,
    mean_below (known := streamsOf g' m) (points := m.named) S.runs]
  · simp only [true_and]
    have := likely_kept (Y := Y) (T := tape) (old := Old x)
      (ready S.runs F R T c p (fun j B hB o ho => (hg j B hB o ho).2 good) Z D) (within S.runs F R Z L D) (agree S.runs R Z)
      (fun j hj => (R.party j).sights.length_eq.symm.trans (c.online j (mem_sdiff.1 hj).1).2.1)
      (fun j r hr => by
        obtain ⟨q, dead, len⟩ := c.runs j r (runs_eq R Z.same j ▸ hr)
        refine ⟨dead, ⟨q, len⟩, fun d => ?_⟩
        have := congrArg (·.attempts) (q.symm.trans d)
        simp [Session.repeated, Session.request, F.attempts.1] at this)
      D.marked.2.2.2.2
      (K := fun o => if ∃ j ∈ x.O, Answer.of (J a.2) (o j) = .refused then pure (none, []) else rest Y x.repeated 1 m o)
      fun o fine => if_neg fun ⟨j, hj, e⟩ => by
        obtain ⟨y, e'⟩ | ⟨y, e'⟩ := fine j (mem_sdiff.2 ⟨hj, disjoint_left.1 (apart F.lays) hj⟩) <;> rw [e'] at e <;> cases e
    rw [show x.repeated.attempts.length = 1 from rfl, Nat.cast_one, one_mul] at this
    exact le_trans (mean_ind_mono _ fun y _ no yes => no ⟨y.1.2, yes⟩) this
  · simp only [Engine.Mem.naming]
    rw [List.map_congr_left fun y hy => tags y (List.mem_append_left _ hy),
      List.map_congr_left fun y hy => tags y (List.mem_append_right _ hy)]
  · unfold Engine.Mem.first
    congr 1
    funext b
    rcases q : x.repeated.attempts[b]? with _ | y
    · rfl
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? q)
      simp only [Option.bind_some, Option.map_some, tags (1, 0) (by simp [Session.repeated]), show m.reqs = _ from reqs_eq R Z]
      rfl
  · obtain ⟨B, B', o, o', e, ho, d, ho', d'⟩ := Z.books j (F.sets.2.1 hj)
    refine ⟨by rw [show k.books j = _ from e]; exact own_two F Z.ne ho d ho' d' Z.tag, onRun_same (Z.same j) fun y hy => ?_⟩
    rw [show k.books j = _ from e]
    obtain rfl | ⟨q, -⟩ := mem_repeated hy
    exacts [by simp, by simp [q]]
end ExactSeeds.Joined.Proof.Carry
