import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainAway
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainClaim
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainStart
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.On
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {r w m : ℕ}
  {S S' F : Kept T} {t t' : Right T} {p : Description G} {x : RecoveryData G}
theorem pub_check (p : Description G) (x : RecoveryData G) : Pub (check (T := T) p x).run :=
  pub_obind (pub_test _) fun _ => pub_obind (pub_H trivial) fun _ => pub_obind (pub_H trivial) fun _ => pub_obind (pub_H trivial) fun _ =>
    pub_obind (pub_all fun _ => pub_obind (pub_H trivial) fun _ => pub_test _) fun _ => ⟨trivial, fun _ => trivial⟩
theorem pub_load (P : Public G) (i : Party G) (y) : Pub (load (T := T) P i y).run := by
  refine pub_obind (pub_all fun _ => pub_obind (pub_seedId ..) fun _ => pub_test _) fun _ =>
    pub_obind (pub_mapM fun _ => pub_H trivial) fun _ => pub_obind ⟨trivial, fun _ => trivial⟩ fun _ =>
    pub_obind (pub_mapM fun _ => pub_piece ..) fun _ => pub_obind (pub_test _) fun _ => pub_obind (pub_test _) fun _ =>
    pub_obind (by rw [noise_answer]; exact ⟨trivial, fun _ => trivial⟩) fun _ => pub_obind (pub_test _) fun _ => trivial
theorem signs_snoc {a : List (Group G × Held G)} {b} (h : S.1.1.signers.length = t.1.signers.length ∧
      ∀ n x y, S.1.1.signers[n]? = some x → t.1.signers[n]? = some y → Signs g C' r S' t' n x y) (l : a.length = b.length)
    (k : ∀ x ∈ a, ∀ y ∈ b, Signs g C' r S' t' S.1.1.signers.length x y) (one : a.length ≤ 1) :
    (S.1.1.signers ++ a).length = (t.1.signers ++ b).length ∧
      ∀ n x y, (S.1.1.signers ++ a)[n]? = some x → (t.1.signers ++ b)[n]? = some y → Signs g C' r S' t' n x y := by
  refine ⟨by simp [h.1, l], fun n x y u v => ?_⟩
  by_cases c : n < S.1.1.signers.length
  · exact h.2 n x y ((List.getElem?_append_left c).symm.trans u) ((List.getElem?_append_left (h.1 ▸ c)).symm.trans v)
  · rw [List.getElem?_append_right (by omega)] at u v
    obtain rfl : n = S.1.1.signers.length := by have := (List.getElem?_eq_some_iff.1 u).1; omega
    exact k x (List.mem_of_getElem? u) y (List.mem_of_getElem? v)
theorem recover (hk : Keeps) : Steps fun x _ _ => x matches .recover .. := by
  intro G T C' ld w g r x S t f _ hx hI hC
  rcases x with _ | _ | _ | _ | ⟨i, x⟩ | _ | _ | _ | _ <;> try cases hx
  cases n : spotted g S.1 (.recover i x) with
  | some y => exact tie_one hk f hI (by simp) (left_spot g (by simp [Call.isOra]) hC.fresh n) fun _ _ d => (d (dead_forged rfl)).elim
  | none =>
  have ha := left_hands g (by simp [Call.isOra]) hC.fresh n
  by_cases h : S.1.1.description = none ∨ ¬ Honest i
  · rw [hands_none h] at ha
    refine tie_one hk f hI (by simp) ha fun _ hE _ => ?_
    have : Keygen.serve C' ld r (.recover i x) t.1 = pure ((false, []), t.1) := by
      simp only [Keygen.serve, hC.params]; split
      · rw [if_neg (h.resolve_left (by simp [*]))]
      · rfl
    rw [eval_right, this]
    exact ⟨rfl, corr_quiet hC f hE rfl rfl hC.fresh (by rw [← hC.away]; rfl) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl⟩
  push_neg at h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h.1
  obtain ⟨nd, hh, -⟩ := hands_recovered g hp h.2 x
  rw [show S.1.1.seed i = 0 by rw [hI.seed]; rfl] at hh
  rw [fixed_hands g nd] at ha
  generalize hL : logOf g (asked g (hands (.recover i x) S.1)) ++ looked g S (.recover i x) = L at ha
  rw [hh, eval_recover] at ha
  refine tie_one hk f hI (by simp) ha fun hI' hE d => ?_
  obtain ⟨F, e1, e2, e3⟩ := live d
  have o : Open t.2 := ⟨hC.lost, hC.won⟩
  have ck := (run_text (g := g) (C' := C') (ld := ld) (i := i) (m := 0) (pub_check p x) i · |>.trans (by rw [eval_check]))
  have tp := hC.params.trans hp
  rw [eval_right]; simp only [Keygen.serve, tp, if_pos h.2, run_map, run_bind, Keygen.recover]
  by_cases c : Checks (reads g i) p x
  swap
  · simp only [if_neg c] at ck hE ⊢
    have k : Hop.eval (reads g i) (unboxed (T := T) p 0 i x).run = none := by rw [unboxed, eval_optionBind, eval_check, if_neg c]; rfl
    have k' : run g C' ld (text i 0 (unboxed p 0 i x)).run t.2 = (none, t.2) := by rw [unboxed, text_bind, run_stop g C' ld (ck _)]
    rw [run_stop g C' ld (ck _)]
    simp only [Option.elim_none, k, k']
    exact ⟨rfl, corr_quiet hC f hE rfl (by simp) hC.fresh (by rw [← hC.away]; rfl) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl⟩
  simp only [if_pos c] at ck hE e1 ⊢
  have e0 := ext_trans hE e1
  have hd : Held' g S p x := fun j => certified_recover hI hp (fun _ a => e1.log (hL ▸ List.mem_append_right _ a)) e3.1 n c
  have lk {m} (k : S.1.1.signers.length ≤ m) l := hC.links m l k
  have lg (a) : ∀ z ∈ S.1.1.log, ∃ y ∈ S.1.1.signers ++ a, y.1.gid = z.1 := fun z b =>
    (hC.logs z b).imp fun _ y => ⟨List.mem_append_left _ y.1, y.2⟩
  rw [run_then g C' ld (ck _)]
  by_cases k : ∃ R ∈ t.1.run, ∃ j V P b, R.sealed j = some (gidOf (plainly g) p x.view x.publicValues, V, P, b)
  · obtain ⟨R, hR, j, V, P, b, s⟩ := k
    obtain ⟨k1, k2, k3⟩ := run_claim f hI hC hp e0 e2 e3 hd hR s
    have all := all_sealed hI hC hp (apart_sub e3.1 e0.log) hd hR s
    obtain ⟨_, _, _, y⟩ := hC.run R hR
    obtain ⟨_, _, _, u⟩ := y.sealed _ _ _ _ _ (all i h.2)
    obtain ⟨-, -, -, -, -, a, z, u1, u2, u3⟩ := y.four _ _ _ _ _ _ _ h.2 u
    rw [show Hop.eval (reads g i) (unbox (T := T) 0 (gidOf (reads g i) p x.view x.publicValues) (number i) (x.certifications i).1).run = some z from u1,
      Option.bind_some, show Hop.eval (reads g i) (load (T := T) x.publicValues i (keys z)).run = some a from u2] at hE ⊢
    rw [run_then g C' ld (by exact k1)]
    refine ⟨rfl, corr_frame hC f hE rfl rfl hC.fresh rfl (by simp only [hC.vk, hC.away, hC.log, hp]; rfl) rfl rfl true
      (by rw [Option.mem_def.1 hR]; rfl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
      (signs_snoc ⟨hC.signers.1, fun n x y a b => signs_frame (hC.signers.2 n x y a b) hE rfl rfl (fun R' a _ => ⟨_, rfl, rfl, by
        rw [Option.mem_unique a hR], by rw [Option.mem_unique a hR]⟩) (fun y a => by rw [k3 y a]; rfl) fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩ rfl ?_ (Nat.le_refl 1))
      (fun m l a => lk (by simp at a; omega) l) (lg _) (fun R' a => ?_) fun a => by simp [a] at hR⟩
    · rintro _ (_ | ⟨_, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
      exact ⟨rfl, rfl, h.2, u3.1, ⟨_, rfl, rfl, u3, fun C hC => seeds_kept (R := R) y h.2 (by rw [all i h.2]; rfl) u3 C hC⟩, fun l => ((lk le_rfl l).2.2 i).trans (lk le_rfl l).1.symm⟩
    · obtain rfl := Option.mem_unique a hR
      exact ⟨_, x.view, x.publicValues, fun j a => ⟨_, all j a⟩, rfl, k2⟩
  · have nc := not_cert f hI hC hp hd fun R a j V P b s => k ⟨R, a, j, V, P, b, s⟩
    obtain ⟨m, q, a1, rfl, a2⟩ := hd i h.2
    obtain ⟨_, a3, -, _, _, _, _, _, _, _, _, z, u⟩ := hI.sealed hp a2
    cases a1.symm.trans a3
    have g1 : ∀ c ∈ t.2.closed, (c.1, c.2.1) ≠ (q.i, gidOf (plainly g) p x.view x.publicValues) := fun c a e => by
      obtain ⟨R, b, V, P, y, s, -⟩ := closed_sealed hC a
      exact k ⟨R, b, c.1, V, P, y, (Prod.mk.inj e).2 ▸ s⟩
    have g2 : ∀ c ∈ t.2.closed, (c.1, c.2.2) ≠ (q.i, (x.certifications q.i).1.2) := fun c a e => by
      obtain ⟨R, b, V, P, y, s, s', v⟩ := closed_sealed hC a
      exact k ⟨R, b, c.1, V, P, y, mac_gid e2 e3.1 (e0.log u.mac.1) (e0.sealed s') (u.mac.2.symm.trans (v.trans (Prod.mk.inj e).2).symm) ▸ s⟩
    have cl : claim t.1 x (groupOf (reads g q.i) p x) = pure none := by
      have : (t.1.run.filter fun R => ∃ j, (R.sealed j).map (·.1) = some (groupOf (reads g q.i) p x).gid) = none :=
        Option.filter_eq_none_iff.2 fun R a b => by
          obtain ⟨j, b⟩ := of_decide_eq_true b
          obtain ⟨⟨_, V, P, y⟩, b, rfl⟩ := Option.map_eq_some_iff.1 b
          exact k ⟨R, a, j, V, P, y, b⟩
      simp only [claim, this]
    let b' : Box' T := { t.2 with pads := (q.i, (x.certifications q.i).1.2) :: t.2.pads, macs := (q.i, gidOf (plainly g) p x.view x.publicValues) :: t.2.macs }
    have e : run g C' ld (text q.i 0 (Repair.recover p 0 q.i x)).run t.2 = (Hop.eval (reads g q.i) (Repair.recover (T := T) p 0 q.i x).run, b') := by
      rw [Repair.recover, text_bind, run_then g C' ld (ck _), eval_optionBind, eval_check, if_pos c, Option.bind_some, unbox,
        LawfulMonad.bind_assoc, text_bind, run_then g C' ld (run_box o _ g2)]
      simp only [LawfulMonad.bind_assoc]
      rw [text_bind, run_then g C' ld (run_mac (by exact o) _ _ _ (by exact g1)), run_text (a := q.i)]
      · simp only [eval_optionBind, eval_H, Option.bind_some]; rfl
      · exact pub_obind (pub_test _) fun _ => pub_obind trivial fun _ => pub_obind (pub_load ..) fun _ => trivial
    rw [eval_recover, if_pos c] at e
    have other : ∃ n, t.1.insts[n]?.map (·.1) = some G.W.h ∧ t.1.mine ≠ some n := by
      obtain ⟨n, q', b1, b2, b3⟩ := hd _ f.honest
      refine ⟨n, ?_, fun b => ?_⟩
      · rw [← List.getElem?_map, seats_eq hC, ← hI.seats, List.getElem?_map, b1, ← b2]; rfl
      · obtain ⟨R, b4, _, b5⟩ := run_hit f hI hC hp (apart_sub e3.1 e0.log) hd (hC.mine.1.symm.trans b) b3
        exact k ⟨R, b4, _, _, _, _, b5⟩
    rw [cl, pure_bind]; dsimp only
    rw [run_then g C' ld (run_keep g C' ld (by exact other) _), run_wmap, e]
    generalize hv : Option.bind _ _ = v at hE ⊢
    obtain ⟨b₂, e₂, hb⟩ : ∃ b₂, run g C' ld ((v.map fun y => ({ t.1 with params := some p, signers := t.1.signers ++ [.inl y] } : Up T)).elim
        (text q.i 0 (unboxed p 0 q.i x)).run fun _ => pure none) b' = (v.elim (Hop.eval (reads g q.i) (unboxed (T := T) p 0 q.i x).run) fun _ => none, b₂) ∧
        (b₂ = b' ∨ b₂ = { b' with pads := (q.i, (x.certifications q.i).1.2) :: b'.pads, macs := (q.i, gidOf (plainly g) p x.view x.publicValues) :: b'.macs }) := by
      cases v
      · refine ⟨_, ?_, .inr rfl⟩
        show run g C' ld (text q.i 0 (unboxed p 0 q.i x)).run b' = (Hop.eval (reads g q.i) (unboxed (T := T) p 0 q.i x).run, _)
        rw [unboxed, text_bind, run_then g C' ld (ck _), eval_optionBind, eval_check, if_pos c, Option.bind_some, unbox,
          text_bind, run_then g C' ld (run_box (by exact o) _ (by exact g2))]
        rw [text_bind, run_then g C' ld (run_mac (by exact o) _ _ _ (by exact g1)), run_text (a := q.i)]
        · simp only [eval_optionBind, eval_H, Option.bind_some]; rfl
        · exact pub_obind (pub_test _) fun _ => trivial
      · exact ⟨_, rfl, .inl rfl⟩
    simp only [e₂]
    have mm : (∀ z ∈ b₂.macs, z ∈ b'.macs) ∧ (∀ z ∈ b₂.pads, z ∈ b'.pads) ∧ b₂ = { t.2 with pads := b₂.pads, macs := b₂.macs } := by
      rcases hb with rfl | rfl
      · exact ⟨fun _ => id, fun _ => id, rfl⟩
      · exact ⟨fun _ a => (List.mem_cons.1 a).elim (· ▸ .head _) id, fun _ a => (List.mem_cons.1 a).elim (· ▸ .head _) id, rfl⟩
    rw [mm.2.2]
    have gv : ∀ y ∈ v.toList, y.1.gid = gidOf (plainly g) p x.view x.publicValues := fun y a => by
      rw [Option.mem_toList, ← hv] at a
      obtain ⟨_, -, a⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a; rfl
    refine ⟨by cases v <;> rfl, ?_⟩
    have : (v.map fun y => { t.1 with params := some p, signers := t.1.signers ++ [.inl y] }).getD t.1 =
        { t.1 with signers := t.1.signers ++ v.toList.map .inl } := by cases v <;> simp [← tp]
    rw [this]
    refine corr_frame hC f hE rfl rfl hC.fresh rfl (by simp only [hC.vk, hC.away, hC.log, hC.params]) rfl rfl
      ((t.1.run.map (·.named)).getD false) (by cases t.1.run <;> rfl) (fun _ => .inl)
      (fun z a => by rcases mm.1 z a with _ | ⟨_, a⟩; exacts [.inr (later_mono nc hE), .inl a]) (fun z a => ?_)
      (signs_snoc ⟨hC.signers.1, fun n x y a b => signs_frame (hC.signers.2 n x y a b) hE rfl rfl (fun R a b => ⟨R, a, b, rfl, rfl⟩)
        (fun _ a => a) fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩ (by simp) (fun y a y' a' => ?_) (by cases v <;> simp))
      (fun m l a => lk (by simp at a; omega) l) (lg _) (fun R a => ?_) fun a => ⟨(hC.plain a).1.group, (hC.plain a).1.log, (hC.plain a).1.links⟩
    · rcases mm.2.1 z a with _ | ⟨_, a⟩
      · exact .inr fun F ms gid a b c d e V P y s k => nc F ms gid (ext_trans hE a) b c d e
          (mac_gid b c.1 ((ext_trans hE a).log u.mac.1) s (u.mac.2.symm.trans k))
      · exact .inl a
    · obtain ⟨y', a'', rfl⟩ := List.mem_map.1 a'
      exact ⟨Option.mem_unique (Option.mem_toList.1 a) (Option.mem_toList.1 a''), fun l => (lk le_rfl l).2.1.trans (lk le_rfl l).1.symm,
        by rw [gv y a]; exact later_mono nc hE⟩
    · obtain ⟨_, _, _, y⟩ := hC.run R a; rw [Option.mem_def.1 a]; exact y.named
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
