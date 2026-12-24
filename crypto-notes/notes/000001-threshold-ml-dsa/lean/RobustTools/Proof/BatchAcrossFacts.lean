import RobustTools.Proof.BatchAcrossDefs
import SeedEngine.Proof.Spare
/-! What the parties of the wider engine read from their state, in terms of the middle game. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {M : G.Program → G.Matching} {m : Mid G} {Γ : Ghost G} {i j : G.H} {n : ℕ} {h : Past G} {B : G.Record}
  {T : G.Track} {P : G.Program} {rid : G.Dg}

theorem mirror_real (hs : Inv X M m Γ none) (i : G.H) (n : ℕ) : mirror (realRun m Γ i n) = m.1.runs i n := by
  cases e : Γ.hist i n with
  | none => simp only [realRun, e, (hs.idle i n e).1]; rfl
  | some h =>
    obtain ⟨B, T, -, -, k⟩ := hs.run i n h e
    have st := k.state
    cases q : m.1.runs i n with
    | unused => rw [q] at st; exact st.elim
    | joining c => rw [q] at st; simp only [realRun, q, e, mirror, st.1]
    | live c => rw [q] at st; simp only [realRun, q, e, mirror, st.1]
    | «over» => simp only [realRun, q, e]; split <;> rfl

theorem mirrors_real (hs : Inv X M m Γ none) (u : G.Table) : (fun j k => mirror ((realOf m Γ u).1.runs j k)) = m.1.runs :=
  funext₂ fun j k => mirror_real hs j k

theorem copied_hist (hs : Inv X M m Γ none) {c : G.Copy} (hc : c ∈ copied (m.1.runs i n)) :
    ∃ h, Γ.hist i n = some h ∧ c = copy h.L ∧ living (realRun m Γ i n) = some h.L := by
  have ne : m.1.runs i n ≠ .unused := fun e => by rw [e] at hc; cases hc
  obtain ⟨h, hh⟩ := Plain.hist_of hs ne
  obtain ⟨B, T, -, -, k⟩ := hs.run i n h hh
  have st := k.state
  cases q : m.1.runs i n with
  | joining c' => rw [q] at st hc; cases hc; exact ⟨h, hh, st.1, by rw [Plain.realRun_joining hh q]; rfl⟩
  | live c' => rw [q] at st hc; cases hc; exact ⟨h, hh, st.1, by rw [Plain.realRun_live hh q]; rfl⟩
  | _ => rw [q] at hc; cases hc

theorem living_hist {L : G.Live} (e : living (realRun m Γ i n) = some L) : ∃ h, Γ.hist i n = some h ∧ h.L = L := by
  unfold realRun at e
  split at e
  · next h _ hh => cases e; exact ⟨h, hh, rfl⟩
  · next h _ hh => cases e; exact ⟨h, hh, rfl⟩
  · split at e <;> cases e
  · cases e

theorem runOn_hist {u : G.Table} {L : G.Live} (e : runOn (realOf m Γ u).1 rid j = some L) :
    ∃ n h, Γ.hist j n = some h ∧ h.L = L ∧ h.rid = rid := by
  unfold runOn at e
  split at e
  · next k =>
    cases e
    obtain ⟨⟨n, a⟩, b⟩ := k.choose_spec
    obtain ⟨h, hh, c⟩ := living_hist a
    exact ⟨n, h, hh, c, by rw [Past.rid, c]; exact b⟩
  · cases e

theorem runOn_eq (hX : X.Ok M) (hs : Inv X M m Γ none) (hh : Γ.hist j n = some h) (hl : living (realRun m Γ j n) = some h.L)
    (u : G.Table) : runOn (realOf m Γ u).1 h.rid j = some h.L := by
  cases e : runOn (realOf m Γ u).1 h.rid j with
  | none =>
    unfold runOn at e
    split at e
    · cases e
    · next k => exact absurd ⟨h.L, ⟨n, hl⟩, rfl⟩ k
  | some L =>
    obtain ⟨n', h', hh', rfl, e'⟩ := runOn_hist e
    rw [(hs.same_run hX hh' hh e').2]

/-- All honest preparers run on the name, with its record and track. -/
structure Here (m : Mid G) (Γ : Ghost G) (P : G.Program) (rid : G.Dg) (B : G.Record) (T : G.Track) : Prop where
  record : m.2.1.F.records rid = some B
  track : m.1.tracks rid = some T
  prog : B.req.prog = P
  filled : (P.preparers \ G.corrupt).Nonempty
  runs : ∀ j ∈ P.preparers \ G.corrupt, ∃ n h, Γ.hist j n = some h ∧ h.rid = rid ∧ copy h.L ∈ copied (m.1.runs j n) ∧
    living (realRun m Γ j n) = some h.L

theorem here (hs : Inv X M m Γ none) (ha : AllIn m.1.runs P rid) : ∃ B T, Here m Γ P rid B T := by
  have all : ∀ j ∈ P.preparers \ G.corrupt, ∃ n h, Γ.hist j n = some h ∧ h.rid = rid ∧ h.P = P ∧ copy h.L ∈ copied (m.1.runs j n) ∧
      living (realRun m Γ j n) = some h.L := fun j hj => by
    obtain ⟨n, c, hc, a, b⟩ := ha.2 j hj
    obtain ⟨h, hh, rfl, l⟩ := copied_hist hs hc
    exact ⟨n, h, hh, b, a, hc, l⟩
  obtain ⟨j, hj⟩ := ha.1
  obtain ⟨n, h, hh, rfl, rfl, -⟩ := all j hj
  obtain ⟨B, T, hB, hT, k⟩ := hs.run j n h hh
  exact ⟨B, T, hB, hT, congrArg (·.prog) k.record.2.1, ha.1, fun l hl => by
    obtain ⟨n', h', a, b, -, c⟩ := all l hl
    exact ⟨n', h', a, b, c⟩⟩

namespace Here
variable (sure : Sure X M) (hs : Inv X M m Γ none) (k : Here m Γ P rid B T)
include sure hs k

omit sure in
theorem name : NameOk X M m Γ rid B T := hs.nameAt k.record k.track
theorem robust : Robust P := k.prog ▸ sure.robust _ _ (k.name hs).carries.parse
theorem good : P.Good (M P) X := k.prog ▸ hs.good sure.profile k.record
omit sure in
theorem run (hh : Γ.hist j n = some h) (e : h.rid = rid) : RunOk X m none j n h B T := hs.runAt hh (e ▸ k.record) (e ▸ k.track)
omit sure in
theorem same (hh : Γ.hist j n = some h) (e : h.rid = rid) : h.P = P :=
  (congrArg (·.prog) (k.run hs hh e).record.2.1).symm.trans k.prog

theorem many : G.f < #(P.preparers \ G.corrupt) := by
  have a := (k.good sure hs).shape.preparers.2
  have b := card_le_card sure.ok.within
  have c := le_card_sdiff G.corrupt P.preparers
  rw [G.plus.2] at b
  omega

theorem carAt_eq (u : G.Table) {s : G.S} {c : G.Car s} {a : G.Address} (ha : P.reads s c = some a) :
    carAt (realOf m Γ u).1 P rid s c ((G.kind s).slot a.slot) = B.car s c ∧
      ∀ l ∈ G.plus.1, carAt (realOf m Γ u).1 P rid s c ((G.kind s).pts.x l) = T.car l s c := by
  obtain ⟨g, hd, hv, hy⟩ := SeedEngine.Points.shares_fill ((G.kind s).isSlot a.slot) Set.univ G.plus.1 (B.car s c) (T.car · s c)
  have ev (z) : carAt (realOf m Γ u).1 P rid s c z = g.eval z := by
    refine SeedEngine.Proof.lagrange_eval _ _ (fun i _ l _ e => (G.kind s).pts.apart i l e)
      ((hd.trans G.plus.2.le).trans_lt (k.many sure hs)) (fun j hj => ?_) z
    obtain ⟨n, h, hh, e, -, l⟩ := k.runs j hj
    have r := (k.run hs hh e).car s c
    rw [k.same hs hh e, ha] at r
    rw [← e, runOn_eq sure.profile hs hh l, hy j trivial]
    exact r.1
  exact ⟨(ev _).trans hv, fun l hl => by rw [ev, hy l trivial, SeedEngine.Points.fill_mem ((G.kind s).isSlot a.slot) _ _ hl]⟩

theorem carOf_eq (u : G.Table) : carOf (realOf m Γ u).1 P rid = B.car := by
  funext s c
  cases ha : P.reads s c with
  | some a => simp only [carOf, ha, Option.map_some, Option.getD_some, (k.carAt_eq sure hs u ha).1]
  | none =>
    simp only [carOf, ha, Option.map_none, Option.getD_none]
    have := (k.name hs).carries
    rw [← k.prog] at ha
    generalize B.car = car at this ⊢
    generalize B.req = y at this ha
    cases this with
    | mk _ _ _ _ _ _ z => exact (z s c ha).symm

theorem track_eq (u : G.Table) :
    thin rid (fun l s c => if (P.reads s c).isSome then carAt (realOf m Γ u).1 P rid s c ((G.kind s).pts.x l) else 0)
      (P.open' fun s c => (P.reads s c).map fun _ => carOf (realOf m Γ u).1 P rid s c) = thin rid T.car T.vals := by
  rw [k.carOf_eq sure hs u, (k.name hs).track.2]
  unfold thin
  congr 1
  · funext l
    split_ifs with hl
    · funext s c
      beta_reduce
      cases ha : P.reads s c with
      | some a => rw [if_pos (by rfl), (k.carAt_eq sure hs u ha).2 l hl]
      | none => rw [if_neg (by simp), (k.name hs).track.1 l s c (k.prog ▸ ha)]
    · rfl
  · rw [← k.prog]; rfl

theorem world_eq (hb : Bare m.2.1.F) (u : G.Table) :
    Extra.values P rid (tbl m u P) (carOf (realOf m Γ u).1 P rid) = m.2.1.world rid B := by
  have t := tbl_streams hs.base (hs.known_of_record k.record) u (P := P)
  rw [k.carOf_eq sure hs u, Extra.values, t.1, t.2, Vault.world, Record.hand, hb.2 _ _ k.record, k.prog]

theorem joined : B.Joined := fun j hj hc => by
  rw [k.prog, (k.robust sure hs).2.1] at hj
  obtain ⟨n, h, hh, e, -⟩ := k.runs j (mem_sdiff.2 ⟨hj, hc⟩)
  exact ((k.name hs).started j).1.2 ⟨n, h, hh, e⟩

theorem first : B.first = none := by
  cases e : B.first with
  | none => rfl
  | some y =>
    obtain ⟨v, -, -, -, -, -, -, ⟨i, n, h, out, hh, hr, ho, -⟩, -⟩ := (k.name hs).first y.1 y.2 e
    have r := (k.run hs hh hr).honest
    rw [k.same hs hh hr, (k.robust sure hs).2.1] at r
    obtain ⟨n', h', hh', e', c, -⟩ := k.runs i (mem_sdiff.2 ⟨r.2.2.1, r.1⟩)
    obtain ⟨rfl, -⟩ := hs.same_run sure.profile hh hh' (hr.trans e'.symm)
    rw [ho] at c; cases c

theorem priv_eq (u : G.Table) : (fun j => (runOn (realOf m Γ u).1 rid j).map (·.priv)) = B.priv := by
  funext j
  cases e : runOn (realOf m Γ u).1 rid j with
  | some L =>
    obtain ⟨n, h, hh, rfl, e'⟩ := runOn_hist e
    exact (k.run hs hh e').record.2.2.1.symm
  | none =>
    cases q : B.priv j with
    | none => rfl
    | some x =>
      obtain ⟨n, h, hh, e'⟩ := ((k.name hs).started j).1.1 (by rw [q]; rfl)
      have r := (k.run hs hh e').honest
      rw [k.same hs hh e', (k.robust sure hs).2.1] at r
      obtain ⟨n', h', hh', rfl, -, l⟩ := k.runs j (mem_sdiff.2 ⟨r.2.2.1, r.1⟩)
      rw [runOn_eq sure.profile hs hh' l] at e; cases e

theorem spoil_eq : (spoilF M m.2.1.F rid).1 = some ((M B.req.prog).rest (m.2.1.F.streams B.req.prog rid), B.car, B.priv) := by
  rw [spoilF_eq k.record (k.prog ▸ (k.robust sure hs).1) (k.joined sure hs) (k.first sure hs)]
end Here

end RobustTools.Proof.Batch
