import Moulin.JStepH
import SpongeJoin.JStepG
import SpongeJoin.JCallJ
/-! What depends on ML-KEM or on the pad in Moulin/JStepH, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Tbl}
  {Ω : Pt → Big} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u L : Lim}

/-- The stored share that the game hands over, and the answer of the model on it. -/
theorem model_hear {R} (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {p : Id} {inp : Bytes} (bi : IsBytes inp) {z : Bytes × Bytes}
    (h2 : w.input W p .batch 0 inp = some z) : ∃ x, Honest W p ∧ FileOk W (party p) x ∧ bytesOf x.name = inp.take 64 ∧
      z = (filePub W (party p) x, fileSec W (party p) x) ∧ ∃ b', Grows b b' ∧ Good Ω b' ∧
      Gives Ω (playR codec L (setup W hW) E (give ((hearRead (W p.1) p.2 inp).toList.map (.hear (party p) (yAt inp 0)))) t b)
        ((hear (opsOf Ω E) (W p.1) (party p) x inp, t), b') := by
  have hon : Honest W p := by
    obtain ⟨y, a, -⟩ := Option.map_eq_some_iff.1 h2
    have m := (List.mem_filter.1 (List.mem_of_find?_eq_some a)).1
    have e := List.find?_some a
    rw [h.files.1] at m
    obtain ⟨v, v1, rfl⟩ := List.mem_map.1 m
    exact of_decide_eq_true e ▸ (h.files.2 v v1).1
  obtain ⟨file, f0, f1, f2, -⟩ := st_input_given [] hW hon h.files.1 h2
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (f2.2 (.inl rfl))
  have fd := (f1 x rfl).1
  have nm := List.find?_some fd
  replace nm : bytesOf x.name = inp.take 64 := of_decide_eq_true nm
  have pv := st_party_val hW hon.1
  refine ⟨x, hon, (h.files.2 _ (List.mem_filter.1 (List.mem_of_find?_eq_some fd)).1).2, nm, (Option.some.inj f0).symm, ?_⟩
  have ny : yAt inp 0 = x.name := by
    have l := congrArg List.length nm
    rw [length_bytesOf, List.length_take] at l
    exact bytesOf_inj ((bytes_yAt bi (by omega)).trans nm.symm)
  obtain ⟨d, d1, d2⟩ := st_find_zip (R := fun d (v : Id × File) => DiskBox (setup W hW) b (party p) d v.2) (y := (p, x))
    (p := fun d : RDisk => decide (d.name = x.name)) (fun d v r k => decide_eq_true (by rw [← r.same.1, of_decide_eq_true k]; exact nm))
    (fun d r => decide_eq_true r.same.1) (h.disk p hon).1 (h.disk p hon).2 fd
  unfold hear
  rw [pv, ny]
  cases hearRead (W p.1) p.2 inp with
  | none => exact ⟨b, .refl b, h.good, rfl⟩
  | some y =>
    have cm : (setup W hW).com (party p).1 = cmtOf (W p.1) (party p).1 := st_com_at p.1
    obtain ⟨b', g1, g2, g3⟩ := hear_play (L := L) (E := E) h.good d2
      (by rw [cm, cmtOf, pv]; exact ⟨hon.1, decide_eq_false (pv.symm ▸ hon.2)⟩) d1 y
    rw [cm] at g1
    exact ⟨b', g2, g3, g1⟩

theorem follows_hear (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Tuned Ω E pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (p inp) :
    Follows code room Rep W hW E pad Ω w s t b u L (.hear p inp) := by
  have si := st_input_blank (W := W) (p := p) (e := .batch) (other := 0) (inp := inp.nat) h.shadow.1 h.shadow.2.2.1
  cases h2 : w.input W p .batch 0 inp.nat with
  | none => exact follows_idle h (by simp only [stepP, step, h2, onto]) (by simp only [red, si, h2, Option.map_none])
  | some z =>
  rw [h2, Option.map_some] at si
  obtain ⟨x, hon, ok, nm, rfl, b₁, g1, g2, g3⟩ := model_hear (L := L) h (st_isBytes_nat inp) h2
  obtain ⟨a1, a2, -, a4⟩ := hR.hear W _ _ hW (tied Ω hE hp) p.1 (party p).2 x inp.nat ((st_party_val hW hon.1).symm ▸ hon.1) ok nm (st_isBytes_nat inp)
  obtain ⟨k1, b₂, k2, k3, k4⟩ := st_both (L := L) (U := setup W hW) (t := t) hR .hear _ _ _ _ _ _ a1 a2 g2
  unfold Lang.marks at a1 a4
  refine ⟨_, _, s, t, b₂, gs, fs, by simp only [stepP, step, h2]; rw [st_onto_map']; exact k1.map _,
    by simp only [red, si, List.length_replicate]; exact st_play_bind g3 (st_play_map k2 _), ?_⟩
  have r := h.grows (g1.trans k3) k4 (u.le_add (.hear p inp))
  exact ⟨r.shadow, by simp only [h.flag, any_fault (fault_noLeak a1), orderly_noLeak a4, not_true_eq_false, decide_false]; rfl, r.good, r.made,
    r.claimed, r.files, r.disk, r.size, fun n Q hQ => ⟨(r.procs n Q hQ).1, by
      have k := (r.procs n Q hQ).2
      split at k
      · exact k
      · obtain ⟨y, y1, y2⟩ := k
        exact ⟨y, y1, y2.stay (.refl _) rfl (fun _ a => a) (fun _ _ _ a => a) (fun _ a => a) fun _ a => a⟩⟩, r.inj, r.keys, r.log, r.counts⟩
end Threshold.Moulin.Ora
