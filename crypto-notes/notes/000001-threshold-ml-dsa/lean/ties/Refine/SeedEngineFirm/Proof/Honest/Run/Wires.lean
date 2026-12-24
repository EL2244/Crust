import Refine.SeedEngineFirm.Statement.HonestRun
import Refine.SeedEngineFirm.Proof.Honest.Gap.Shares
import Refine.SeedEngineFirm.Proof.Honest.Whole.Turn
import Refine.SeedEngineFirm.Proof.Honest.Rows.Typed
/-! # The wires of an honest run are shared -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Run
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing now_eq)
open Whole (Steady Sends Blind stands mid someone shared_more)
open Rows (Single Func ran_live ran_func)
open Round (values_of)
open Refine.SeedEngineFirm.Proof.Safe (Free)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x : ℕ → Member} {D : Desk} {w : ℕ} {m : ℕ → Bytes} {o : Option (ℕ → Bytes)}

theorem single (F : FirmOk P) (S : Sited P) : Single P := by
  refine ⟨fun p hp q hq o a b => Rows.flat_at S.wires hp hq (List.mem_append_left _ (Option.mem_toList.2 a)) (List.mem_append_left _ (Option.mem_toList.2 b)),
    fun p hp q hq o a b => ((F.fresh p hp o a).2 q hq b).symm, fun p hp u hu => (F.fresh p hp u hu).1, fun ⟨c, i⟩ ⟨c', i'⟩ r r' p a b => ?_⟩
  have t {c i} (r : IsRing P (c, i)) : i < (tallies P)[c]!.tests.val.length := by simpa [ringsOf] using r.2
  obtain rfl : c = c' := Rows.flat_at S.checks r.1 r'.1 (List.mem_flatMap.2 ⟨_, bang_mem (t r), a⟩) (List.mem_flatMap.2 ⟨_, bang_mem (t r'), b⟩)
  rw [Rows.flat_at ((List.nodup_flatMap.1 S.checks).1 _ (bang_mem r.1)) (t r) (t r') a b]
theorem in_a_run (G : Proceeds aes k T P x D o) : FirmOk P ∧ P.run = true :=
  let ⟨F, e⟩ := Whole.together_plan G.together; let ⟨j, hj⟩ := someone F; ⟨F, e j hj ▸ (ran_live (G.once j hj)).run⟩
theorem not_last (F : FirmOk P) (r : P.run = true) : ¬ IsLast P w := fun ⟨_, h, _⟩ => by simp [dealers, (online_of F r).unlinked.1] at h
/-- A drawn wire of a run is a mask or a blind. -/
theorem early (F : FirmOk P) (r : P.run = true) (hw : w < P.nodes.val.length) (d : Batch.Proof.Safe.IsDrawn P w) (n : ¬ DrawnFrom P w .RunBlind) : Safe.Early P w := by
  obtain ⟨G, a, e | e⟩ := d
  swap
  · exact absurd e (Safe.no_second F hw G a)
  have N := (F.nodes w hw).2.2.2.2
  rw [e] at N
  rw [Safe.Early, if_pos r]
  exact ⟨G, a, .inl e, (((online_of F r).regions _ (region_eq N.1 ▸ List.getElem_mem N.1)).2.resolve_left fun c => n ⟨G, a, .inl e, c⟩).1⟩

/-- The memories m of all parties agree with the table, and the code holds them. -/
structure Held (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) (names : List Bytes) (m : ℕ → Mem) (S : ℕ → Prop) : Prop where
  each : ∀ j ∈ members (preparers P), Func aes (k j) names P (m j) S ∧ Within (m j) (pointsOf T j) ∧ ∃ s, Stands P s (m j)
theorem fits (F : Framed P) {s m u} (S : Stands P s m) (hu : u < P.publics.val.length) (t : (m.publics u).There) : Gap.Fits P u (m.publics u) := by
  refine ⟨fun r => r ▸ values_of F.degree (Pair.told_of_vec F.degree (S.publics.at hu (not_picks (by simp [r]))) t), fun r => ?_⟩
  obtain ⟨a, -, l, e⟩ := (S.publics.any hu).picks r t
  rw [e, nats_length, l]
theorem held_shared {names y S r} (F : FirmOk P) (run : P.run = true) {setup seed} (O : OneSetup P.terms setup seed (preparers P) k) (R : Builder.Aligned P)
    (H : Held aes k T P names y S) (g : GivenBefore T P r) : ∀ w < P.nodes.val.length, (node P w).ready.val < r →
      (∀ j ∈ members (preparers P), ((y j).points w).There) →
      ∃ e, Shared P (node P w).ring (node P w).count.val (node P w).slot.val (preparers P) P.terms.f.val (T.points · w) e := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
  intro hw lt th
  have N := F.nodes w hw
  have hm := F.toFramed.degree
  have B := online_of F run
  have mem := node_eq hw ▸ List.getElem_mem hw
  obtain ⟨j0, h0⟩ := someone F
  have at' {j a} (hj : j ∈ members (preparers P)) (t : ((y j).points a).There) : T.points j a = (y j).points a := (H.each j hj).2.1.1 a t
  have pub {j u} (hj : j ∈ members (preparers P)) (t : ((y j).publics u).There) : T.publics u = (y j).publics u := (H.each j hj).2.1.2 u t
  rcases Safe.op_cases P w with e | e | ⟨G, i, e⟩ | e
  · exact ⟨_, g w (by simp [givens, hw, e]) lt⟩
  · obtain ⟨s, hs, q⟩ := B.shown w hw e
    obtain ⟨p, hp, rfl⟩ := exists_step hs
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Batch.Proof.Safe.out_facts (F.steps p hp) ho).1
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Safe.has_public F hp)
    obtain ⟨W1, W2, W3⟩ := Rows.place_wires F.toFramed hp
    have K j hj := (H.each j hj).1.kept p hp a ha o ho u hu (th j hj)
    have pu j hj := ((H.each j hj).1.replies p hp u hu).2 (K j hj).1
    obtain ⟨-, G, i, q, -⟩ := (B.masks p hp a ha).1
    have n := (F.nodes _ (W1 a ha).1).2.2.2.2
    rw [q] at n
    obtain ⟨v, sh⟩ := ih a.val ((F.places _ hs).2.2.2.2.1 a ha o ho) (W1 a ha).1 (by omega) fun j hj => (K j hj).2.1
    have nz : ∀ n, (step P p).ring ≠ .Z n := fun n c => by
      have st := (F.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [((F.places _ hs).2.2.2.1 n c).1] at st
      simp [st.1.1] at ha
    rw [(W1 a ha).2.1, (W1 a ha).2.2, ← R.masks _ hs a ha o ho] at sh
    rw [(W2 o ho).1.2.1, (W2 o ho).1.2.2]
    obtain ⟨s, St⟩ := (H.each j0 h0).2.2
    have val := values_of hm (Pair.told_of_vec hm (St.publics.at (W3 u hu).1 (W3 u hu).2.2.2) (pu j0 h0))
    rw [(W3 u hu).2.1, (W3 u hu).2.2.1, ← pub h0 (pu j0 h0)] at val
    have ring : Pair.Placed (step P p).ring := by
      rcases (F.places _ hs).1 with (c | c | c | c) | c | ⟨n, p, ⟨c, le⟩ | ⟨c, le⟩⟩
      exacts [.inr (.inl c), .inl (.inl c), .inl (.inr (.inl c)), .inl (.inr (.inr (.inl c))), .inl (.inr (.inr (.inr (.inl c)))),
        absurd c (nz n), .inl (.inr (.inr (.inr (.inr ⟨n, c, p, by have := F.rings.1; omega⟩))))]
    exact ⟨_, shared_more (Gap.plus_reply F.terms ring nz (F.steps p hp).2.1 sh val) (fun _ => id) le_rfl fun j hj => by
      rw [at' hj (th j hj), (K j hj).2.2, at' hj (K j hj).2.1, pub hj (pu j hj)]⟩
  · replace e := e.resolve_right (Safe.no_second F hw G i)
    exact ⟨_, Whole.drawn_shared (aes := aes) (rid := names[(region P G.val).«name».1.val]!) F O hw e fun j hj => by
      simp [at' hj (th j hj), (H.each j hj).1.drawn w hw G i e (th j hj), Rows.drawnAt, Whole.drawnFor, drawnOn, e]⟩
  have K j hj := (H.each j hj).1.sums w hw e (th j hj)
  obtain ⟨s, St⟩ := (H.each j0 h0).2.2
  obtain ⟨v, sh⟩ := Gap.sum_shared F hw e (B.wires _ mem).2.1 (x := T.points) (u := T.publics) (fun a ha => R.sums _ mem a ha ▸ ih a (Terms.before N a ha)
    ((Terms.before N a ha).trans hw) (((Parts.feeds N).1 a ha).1.trans_lt lt) fun j hj => (K j hj).1.1 a ha) fun p hp =>
      pub h0 ((K j0 h0).1.2 p hp) ▸ fits F.toFramed St (Rows.coefficient_lt N hp) ((K j0 h0).1.2 p hp)
  exact ⟨v, Batch.Proof.Safe.local_bit N e ▸ Gap.of_shares hm (.inl rfl) (sh.congr (fun j hj => by
    rw [at' hj (th j hj), (K j hj).2]
    exact Rows.linear_congr (fun a ha => at' hj ((K j hj).1.1 a ha)) fun p hp => pub hj ((K j hj).1.2 p hp)) rfl)⟩

section
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (G : Proceeds aes k T P x D (some m))
include W A L G
/-- The messages on their way are those of a round. -/
theorem sending : ∃ u d z, Steady aes k T P u d ∧ Sends aes k T P d u z x m := by
  obtain ⟨C, B, h⟩ := stands W A L G.together G.keys
  obtain ⟨j, hj⟩ := someone C.firm
  have V := ran_live (G.once j hj)
  have nj : (x j).now ≠ .Joining := fun c => by rcases V.phase with q | q <;> cases q.symm.trans (now_eq c nofun).2
  obtain ⟨d, -, u, s, e, h⟩ := h.resolve_left fun c => nj (c.2 j hj)
  refine (h.resolve_left fun c => ?_).elim fun z S => ⟨u, d, z, s, S⟩
  cases (Whole.inv W A L (G.keys.2 j hj) (B j hj)).2.2.2 with
  | commit _ q => exact nj q
  | reveal q => exact nj q
  | round q => have := q.round; rw [e j hj, (C.each j hj).2.1] at this; omega
  | lock _ _ _ _ _ q => cases V.run.symm.trans q
theorem held : ∃ names d, Whole.EarlyOn T P ∧ Held aes k T P names (fun j => (x j).mem) (fun p => (step P p).round.val ≤ d) ∧
    ∀ j ∈ members (preparers P), (x j).done = d ∧ ∀ w, Free P w → (node P w).ready.val ≤ d → ((x j).mem.points w).There := by
  obtain ⟨u, d, z, s, S⟩ := sending W A L G
  have C := (stands W A L G.together G.keys).1
  obtain ⟨j0, h0⟩ := someone C.firm
  refine ⟨(x j0).names, d, s.early, ⟨fun j hj => ?_⟩, fun j hj => ?_⟩ <;> have M := mid s S hj
  · have f := ran_func (G.once j hj) (M.sent.1.symm ▸ single C.firm G.rules.1)
    have st := Rows.ran_stands W (G.keys.2 j hj) (G.once j hj)
    unfold Rows.Pure at f
    rw [M.sent.1, M.sent.2.1, (C.same j hj j0 h0).1] at f
    exact ⟨f, (S.each j hj).2.1, M.sent.1 ▸ st⟩
  · refine ⟨M.sent.2.1, fun w f le => ?_⟩
    have a := M.pre.after.mems
    have b := M.pre.after.waits
    rw [M.ready.1, M.ready.2.2.1, M.start.2.2] at a b
    rw [M.post.mem.2 w (M.ready.1.symm ▸ Whole.free_off f)]
    exact Safe.there a b f le fun _ => by omega
end
theorem free (F : FirmOk P) (run : P.run = true) (hw : w < P.nodes.val.length) (n : ¬ Batch.Proof.Safe.IsDrawn P w) : Free P w :=
  Safe.free_stays F run ⟨hw, by rcases Safe.op_cases P w with e | e | e | e; exacts [.inl e, .inr (.inl e), absurd e n, .inr (.inr e)],
    by simp [Lives, F.kind.2.2.2.2.1]⟩
theorem wires_shared : RunWiresShared := fun W X aes A L P k T x D m r G hd V g w hw lt nb => by
  obtain ⟨F, run⟩ := in_a_run G
  obtain ⟨names, d, E, H, th⟩ := held W A L G
  obtain ⟨setup, seed, O⟩ := G.keys.1
  suffices ∃ e, Shared P (node P w).ring (node P w).count.val (node P w).slot.val (preparers P) P.terms.f.val (T.points · w) e from
    this.elim fun e s => by rw [SharedIn, V w hw e ((if_neg (not_last F run)).mpr s)]; exact s
  by_cases c : Batch.Proof.Safe.IsDrawn P w
  · exact E w hw (early F run hw c nb)
  · exact held_shared F run O G.rules.2.1 H g w hw lt fun j hj => (th j hj).2 w (free F run hw c) (by have := hd j hj; have := (th j hj).1; omega)

end Refine.SeedEngineFirm.Honest.Run
