import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyMain
open MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : MoulinMajority.Setup} {X : Tables} {log : List Point}

theorem trk_drawn (n : ℕ) : Trk X log (game (drawn n) : Host G _) (drawn n) fun _ a b => a = b ∧ a.length = n :=
  fun _ => .draw fun _ => .ret ⟨rfl, _, rfl, rfl, List.length_ofFn⟩
theorem decode_small {l : List Bytes} (few : l.length ≤ 8) (h : ∀ p ∈ l, p.length ≤ 8192) : MoulinMajority.decodeParts (MoulinMajority.encode l) = some l := by
  have big {n : ℕ} (u : n < 2 ^ 20) : n < 2 ^ 2037 := u.trans_le (@Nat.pow_le_pow_right 2 (by decide) 20 2037 (by decide))
  refine MoulinMajority.Byte.decode_encode l ((MoulinMajority.Byte.encode_length_le l fun p m => big (by have := h p m; omega)).trans_lt (big ?_))
  have := List.sum_le_card_nsmul (l.map fun p => 256 + p.length) 8448 (by
    intro x m; obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m; have := h p mp; omega)
  rw [List.length_map, smul_eq_mul] at this
  have := Nat.mul_le_mul_right 8448 few
  omega
theorem hashed_length (w y) : (X.hashed w y).length = 64 := List.length_ofFn
def keyAt (X : Tables) (key : MoulinMajority.KeyInfo) : Bytes := let T := MoulinMajority.ofQ (nth key.t)
  X.hashed "key" [List.ofFn key.rho, MoulinMajority.pack [(true, 1536)] T, X.hashed "image" [MoulinMajority.pack [(true, 1536)] (MoulinMajority.ofQ (nth ((X.ora (.a key.rho)).app fun n => (T n).2)))]]
theorem batched_plain (St : Step) (Fo : Forms) (Lo : Loaded) (E : Ending) : ∀ (G : MoulinMajority.Setup) (k : MoulinMajority.Kit G) X (a : CorruptReply G) files S i K n log,
    let t : MoulinMajority.Task G := .batch (List.toFinset S) a.key K
    Indexed k t i → t.partyList = S → Filed k.K.key a files (X.hashed "cohort" [files.1]) →
    Trk X log (batchBody ofModel i (model k.K a.key) a files S K n) (batchOn a S i K n) fun _ y z => Alike t y.1 z.1 ∧ y.2 = z.2 := by
  intro G k X a files S i K n log t ok hS ⟨_, _, _, hash, hname, origin, ho, rep⟩
  obtain ⟨K, kk, ww⟩ := K
  obtain rfl : kk = 0 := ok.plain
  obtain rfl : ww = 0 := ok.batch.1.2.2.2.2.2.2.elim (·.2) fun u => by omega
  rw [batchBody, batchOn]
  simp only [show (MoulinMajority.Task.batch S.toFinset a.key ⟨K, 0, 0⟩).slots = 0 from rfl, show (MoulinMajority.Task.batch S.toFinset a.key ⟨K, 0, 0⟩).afterCommit = t from rfl,
    if_true, List.append_nil, List.cons_append, List.nil_append]
  refine (trk_drawn 64).bind fun l₁ nu _ _ ⟨e, hnu⟩ => e ▸ (trk_drawn 64).bind fun l₂ dr _ _ ⟨e, hdr⟩ => e ▸ ?_
  refine Trk.skip (evals_ora _) (Trk.skip (evals_hashAt _ _) (Trk.skip (evals_hashAt _ _) ?_))
  set parts := [MoulinMajority.text "moulin-m-1", MoulinMajority.le 1 2, MoulinMajority.le 1 K, a.committee, MoulinMajority.counted (S.map G.point), a.name, keyAt X a.key] with hp
  have roster : a.committee.length = 64 := hash ▸ hashed_length _ _
  have len : S.length ≤ 128 := by
    have := MoulinMajority.Linking.Keep.card_on ok.ok.1 t.committee; have := card_le_card ok.batch.1.1; rw [← hS]; simp [MoulinMajority.Task.partyList]; omega
  have dec : MoulinMajority.decodeParts (MoulinMajority.encode parts) = some parts := decode_small (by simp [hp]) (by
    simp [hp, roster, hname, keyAt, hashed_length, MoulinMajority.le, MoulinMajority.counted, List.length_flatMap, MoulinMajority.text, Function.comp_def]; omega)
  have pl : (MoulinMajority.pack [(true, 1536)] (MoulinMajority.ofQ (nth a.key.t))).length ≤ 8192 := (MoulinMajority.Byte.pack_length _ _).le.trans (by simp [MoulinMajority.Form.size, MoulinMajority.width])
  have nm : ((MoulinMajority.decodeParts files.2).getD []).getD 1 [] = a.name := by
    rw [rep, MoulinMajority.Approvals.Report.write, decode_small (by simp) (by
      rcases ho with rfl | ho <;> simp [*, MoulinMajority.text])]
    rfl
  have seats : (G.members a.key.committee).filter (G.point · ∈ S.map G.point) = S.toFinset := by
    ext j
    rw [mem_filter, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨u, b, hb, e⟩ => ?_, fun u => ⟨ok.batch.1.1 (List.mem_toFinset.2 u), j, u, rfl⟩⟩
    exact (ok.ok.1.2 a.key.committee).1.injOn (ok.batch.1.1 (List.mem_toFinset.2 hb)) u e ▸ hb
  let D : RunState G := { l := first t i parts, key := a.key, nu := nu, dr := dr }
  let s : Session G := { t := t, job := .batch D, log := some { parts := parts } }
  obtain ⟨x, f, fl⟩ : ∃ x f, t.plan.party t i = .send x f := ⟨_, _, rfl⟩
  have sh : Shape 17 (.send x f) 0 := fl ▸ shape_party ok.kind2
  obtain _ | _ | ⟨-, sp, st, sh⟩ := sh
  have C : Chron X (first t i parts) [] (first t i parts) (.send x f) := fl ▸ Chron.start
  have S₀ := stood ok.kind2 C
  have d : Desks t a.key nu dr [] (first t i parts) D := ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun, rfl⟩
  have bo := computes_boarding (r := {}) ok.kind2 S₀ d nofun
  have R : Rest X s.job.run ((s.tape ++ (none : Option Cargo).toList).map Cargo.got) (stepsFrom (.send x f) D) :=
    (rest_refl _).of_eq (fl ▸ job_batch D)
  rw [steps_send] at R
  have R' := Rest.send R (by rw [lively_eq st]; exact bo)
  rw [lively_eq st, sp] at R'
  have run := runOn_trade (s := s) rfl (sound_at ok S₀ (by simp) (word_fits ok.kind2 rfl hnu hdr _)) rfl R'
  set b := boardAt (first t i parts) (wordAt X a.key nu dr (first t i parts) [] {}) with hb
  have opens' : ∃ l, Runs X (opens a.key files.1 files.2 (S.map G.point) ⟨K, 0, 0⟩ (nu, dr)).run l
      (some (some (Session.board { s with tape := s.tape ++ [] } b, MoulinMajority.encode parts))) := by
    have olds : ∃ L, t.partyList = i :: L := by
      have := ok.least
      cases e : t.partyList with
      | nil => rw [e] at this; cases this
      | cons a L => rw [e] at this; cases this; exact ⟨_, rfl⟩
    obtain ⟨L, olds⟩ := olds
    rw [opens]
    simp only [seats, nm]
    rw [show (MoulinMajority.Task.batch S.toFinset a.key ⟨K, 0, 0⟩).partyList = i :: L from olds]
    refine ⟨_, runs_bind (runs_compute (a := keyAt X a.key) ((computes_ora _).bind ((computes_hashAt _ _).bind (computes_hashAt _ _))))
      (runs_bind (l' := [] ++ stepped X s none) (runs_compute (computes_hashAt _ _)) ?_)⟩
    rw [hash]
    refine runs_map (a := some (some _)) (runs_map (a := some (some none, _)) ?_)
    rw [Session.turn, if_pos ⟨rfl, rfl⟩]
    exact runs_bind run (runs_pure _)
  obtain ⟨l₃, op⟩ := opens'
  refine Trk.call op ?_
  have := sends (task := MoulinMajority.encode parts) (n := n) (c := 0) (v := {}) (log := l₃ ++ l₂) (fuel := 19) (s := Session.board { s with tape := s.tape ++ [] } b)
    ok hnu hdr St Fo E C (by simp) sp d nofun
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, R'⟩ rfl rfl
    ⟨fun _ => ⟨_, rfl, keeps_first⟩, by simp⟩ nofun (fun r l => landed ok hnu hdr St Fo Lo E (sh r l)) rfl
  rw [← fl] at this
  have last := this.bind (g := pure) (f := fun y : (Option Told × Bool) × List Bytes => (if y.2.length < 17 then pure (y.1.1, y.1.2, []) else
      game (MoulinMajority.ByteBlame.hashAt "rid" ((MoulinMajority.decodeParts (MoulinMajority.encode parts)).getD [] ++ sixties (y.2.headD []))) >>= fun r => pure (y.1.1, y.1.2, [r]) : Host G _)) (Q' := fun _ y z => Alike t y.1 z.1 ∧ y.2 = z.2) fun l y z _ ⟨a1, a2, a3⟩ => by
    split_ifs with u
    · exact trk_pure ⟨a1, Prod.ext a2 (by rw [a3, if_pos u])⟩
    · refine Trk.own (evals_hashAt _ _) fun _ _ => ?_
      rw [dec]; exact trk_pure ⟨a1, Prod.ext a2 (by rw [a3, if_neg u]; rfl)⟩
  rw [bind_pure] at last
  unfold hostEnd gameEnd at last
  erw [LawfulMonad.bind_assoc] at last
  simp only [ map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind] at last ⊢
  exact last
end Refine.MoulinMajorityFull.Coordinator.Early
