import Moulin.JCall
import SpongeJoin.JCallI
import SpongeJoin.JCallH
/-! What depends on ML-KEM or on the pad in Moulin/JCall, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {L : Lim} {U : Setup} {E : Env} {Ω : Pt → Big} {t : RWorld K} {b : BK} {h : Nat} {rp : RProc K} {P : SP}
theorem call_box (hI : SInv U P) (hS : ¬ Stuck P) (hp : t.procs[h]? = some rp) (hB : Box U b rp P) (hG : Good Ω b) (hA : Approved t P)
    (c1 : t.rids.length < L.n) (c2 : t.blocks + 8 ≤ 8 * L.n) (c3 : P.hd.kind = .keygen → P.cs = none → t.kgs.length < L.g)
    (e : Entry) (inp msg : Bytes) : let r := call (opsOf Ω E) U P e inp msg
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h e inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P e inp msg r t' b' := by
  obtain ⟨H, rfl⟩ := hB.eq_lift
  have d : P.dead = false := Bool.eq_false_iff.2 fun c => hS (.inl c)
  have n0 := play_none (L := L) (E := E) (e := e) (inp := inp) (msg := msg) hG hp hB hA
  unfold call
  dsimp only
  rw [if_neg (by rw [d]; nofun)]
  cases e with
  | first => exact box_first hI d hp hB hG hA c1 inp msg
  | step => exact box_step hp hB hG hA hI hS c2 c3 inp msg
  | begin => exact box_begin d hp hB hG hA (.inl rfl) inp msg
  | assist => exact box_begin d hp hB hG hA (.inr rfl) inp msg
  | phase => exact box_phase hI d hp hB hG hA inp msg
  | free => exact box_free hI d hp hB hG hA inp msg
  | close => exact box_close d hp hB hG hA inp msg
  | handed => exact box_handed hI d hp hB hG hA inp msg
  | _ => exact n0
theorem stuck_box (hI : SInv U P) (hS : Stuck P) (hp : t.procs[h]? = some rp) (hB : Box U b rp P) (hG : Good Ω b) (hA : Approved t P)
    (f : Face) (hf : f.up = false → P.dead = true) (e : Entry) (inp msg : Bytes) :
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U f P.p h e inp msg)) t b) ((.quiet, t'), b') ∧
      Moves U E Ω t b h P e inp msg (still P) t' b' := by
  obtain ⟨H, rfl⟩ := hB.eq_lift
  have n0 := play_none (L := L) (E := E) (e := e) (inp := inp) (msg := msg) hG hp hB hA
  have one : ∀ {s : RWorld K} (c : RCmd K), Moulin.Near t s → Aimed h c → ∃ t' b', Gives Ω (playR codec L U E (give [c]) s b) ((.quiet, t'), b') ∧
      Moves U E Ω t b h P e inp msg (Spec.still P) t' b' := fun c n a => play_near (r := Spec.still P) n hG (by
    have n' := n.trans (near_wake _ c)
    rw [stuck_cmd hI hS (n'.same.1 ▸ hp) a]
    exact does_still (n'.same.1 ▸ hp) hB (hA.near n'))
  unfold cmds stepCmds
  cases e <;> dsimp only <;> repeat' split
  all_goals first
    | exact n0
    | exact one _ (Moulin.Near.refl t) rfl
    | skip
  · next u _ =>
    refine play_one (r := Spec.still P) hG ?_
    have e : (t.wake (.drop h)).procs[h]? = some (lift P H) := hp
    have z : ({ lift P H with dead := true } : RProc K) = lift P H := by unfold lift; rw [hf (Bool.eq_false_iff.2 u)]
    simp only [rstep, e, z]
    exact does_quiet hB hA rfl
/-- Round 1. eks are the keys of the places, and old is the loaded stored share. -/
theorem hello_box {p : Party} {hd : E2E.Head} {name : Option Y} (per : Nat) (seed : Y) (eks : Place → Bytes) (old : Option File)
    (hG : Good Ω b) (hp : p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false) (hA : RAdmit U t p hd name)
    (hn : (hd.kind ≠ .reshare → hd.newDesc = hd.desc) ∧ (hd.kind ≠ .keygen → hd.kh.isSome ∧ name.isSome) ∧ ∀ d, (U.com d).order = d)
    (own : b.2.keys p = some (keysOf (Ω (.key p))))
    (hk : ∀ j ∈ keyPlaces (U.par hd) (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2),
      if (U.par hd).C j then t.eks (partyAt hd j) = some (eks j) else ∃ dk, b.2.keys (partyAt hd j) = some (eks j, dk))
    (ho : match (if hd.kind = .keygen then none else rloads t p hd name), old with
      | none, none => True
      | some d, some x => DiskBox U b p d x
      | _, _ => False)
    (c1 : t.procs.length < L.n) (c2 : hd.kind ≠ .batch → ∀ p, b.1.cnt p < L.r) :
    let r := hello (opsOf Ω E) U p hd name per seed (keysOf (Ω (.key p))).1 (keysOf (Ω (.key p))).2 (bytesOf (Ω (.hedge p)).y) eks old
    ∃ t' b' rp, Gives Ω (playR codec L U E (give ((if hd.kind = .batch then [] else [.okRun p (grant (hd, name))]) ++
        [.task p hd name per seed])) t b) ((r.1, t'), b') ∧
      Ext b b' ∧ b'.2 = b.2 ∧ (∀ p, b'.1.cnt p ≤ b.1.cnt p + if hd.kind = .batch then 0 else 1) ∧ Good Ω b' ∧
      t'.procs = t.procs ++ [rp] ∧ Box U b' rp r.2 ∧ SInv U r.2 ∧
      (t'.eks = t.eks ∧ t'.appr = t.appr ∧ t'.disk = t.disk ∧ t'.log = t.log ∧ t'.rids = t.rids ∧ t'.blocks = t.blocks ∧ t'.kgs = t.kgs) ∧
      ∀ coins : Bytes, per = num (coins.drop 64) → seed = yAt coins 0 → NonceAt Ω b' r.2 coins := by
  intro r
  have ad : ¬ ¬ (p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false ∧ RAdmit U t p hd name ∧
      ∀ j ∈ keyPlaces (U.par hd) (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2), (U.par hd).C j →
        t.eks (partyAt hd j) ≠ none) := fun c => c ⟨hp.1, hp.2, hA, fun j hj z => by
    have := hk j hj
    rw [if_pos z] at this
    rw [this]; nofun⟩
  obtain ⟨b', rp, x1, x2, x3, x4, x5, x6, x7, x8⟩ := rhello_box (L := L) (E := E) per seed eks old hG hp hA hn own hk ho c2
  refine ⟨{ t with procs := t.procs ++ [rp] }, b', rp, ?_, x2, x3, x4, x5, rfl, x6, x7, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, x8⟩
  by_cases k : hd.kind = .batch
  · rw [if_pos k]
    show Gives Ω (((rstep U L.cap E L.n false t (.task p hd name per seed)).bind fun r => .ret (r.1, r.2)).via _ b) _
    rw [bind_ret]
    simp only [rstep]
    rw [if_neg ad, if_neg (Nat.not_le.2 c1), if_pos k]
    exact x1
  · rw [if_neg k]
    show Gives Ω (((rstep U L.cap E L.n false { t with okRun := (p, grant (hd, name)) :: t.okRun } (.task p hd name per seed)).bind
      fun r => .ret (r.1, r.2)).via _ b) _
    rw [bind_ret]
    have gr : RGrants p hd name (grant (hd, name)) := by
      unfold RGrants
      split
      · next c =>
        have := hA.2.2.2
        rw [c] at this
        exact ⟨this.2.2.2.1, hn.1 (by rw [c]; nofun)⟩
      · next c => exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, (hn.2.1 c).1⟩⟩
    simp only [rstep]
    rw [if_neg (by exact ad), if_neg (Nat.not_le.2 c1), if_neg k, List.find?_cons_of_pos (by exact decide_eq_true ⟨rfl, gr⟩)]
    simp only [List.erase_cons_head]
    exact x1
end Threshold.Moulin.Ora
