import MoulinProg.SOpen
import MoulinProg.SAdm
/-! The task of a new party of a resharing. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Sj
theorem keyIn_some {b : Bytes} {k : Key} (h : keyIn b = some k) : k.t.length = 1024 ∧ keyBytes k = b := by
  unfold keyIn at h
  split at h
  · next c => cases h; exact choose_spec c
  · cases h
theorem keyIn_none {b : Bytes} (h : ∀ k : Key, k.t.length = 1024 → keyBytes k ≠ b) : keyIn b = none := dif_neg fun ⟨k, a, c⟩ => h k a c
theorem keyIn_has {k : Key} (h : k.t.length = 1024) : ∃ k', keyIn (keyBytes k) = some k' := ⟨_, dif_pos ⟨k, h, rfl⟩⟩
def Cond (c : Moulin.Com) (d d' : Nat) (inp : Bytes) : Prop := SetOk c inp ∧ inp.getD 64 0 = 0 ∧ inp.getD 65 0 = 0 ∧ inp.getD 66 0 = 0 ∧ d' < d
def rest (inp : Bytes) : Bytes := inp.drop (68 + (Moulin.setOf inp).length)
def task (w d d' : Nat) (inp : Bytes) (k : Key) : E2E.Head := ⟨.reshare, 0, d', toFin (Moulin.setOf inp), d, some k, 0, w⟩
variable {w me d d' : Nat} {c c' : Moulin.Com} {file : Option File} {inp : Bytes}
theorem none1 (h : ¬ Cond c' d d' inp) : taskOf .join me d d' c c' file inp w = none := by
  show (keyIn (rest inp)).bind _ = none
  cases keyIn (rest inp) with
  | none => rfl
  | some k => exact if_neg h
theorem none2 (h : keyIn (rest inp) = none) : taskOf .join me d d' c c' file inp w = none := by
  show (keyIn (rest inp)).bind _ = none
  rw [h]; rfl
theorem some1 {k : Key} (e : keyIn (rest inp) = some k) (h : Cond c' d d' inp) :
    taskOf .join me d d' c c' file inp w = some (task w d d' inp k, some (yAt inp 0)) := by
  show (keyIn (rest inp)).bind _ = _
  rw [e]; exact if_pos h
theorem refused {W h o} {d d' : Num} {i seed hedge ek ek' file a b inp coins} (e : ∀ w, taskOf .join i.val d d' (W d) (W d') file inp w = none) :
    Started W h o d d' i .join seed hedge ek ek' file a b inp coins [.commit ((Lang.zeros a).toList, (Lang.zeros b).toList), .reply [] []] := by
  unfold Started
  rw [e]
  exact idle_blank _ _ _ a b
theorem opening {o : Ops} {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {w : Nat} (wl : w < 2 ^ 512) {d d' : Num} {i : Fin 128} {seed hedge : Bytes} {ek ek' : Nat → Bytes}
    {file : Option File} {x : Bytes × Bytes} {inp coins : Bytes} (g : Given W d d' i .join seed hedge ek ek' file x inp coins) {k : Key} {per : Nat} {sd : Y}
    (C : Cond (W d') d d' inp) (hk : k.t.length = 1024) {hd kt tk msg priv : Vec} (bm : Bnd msg 256) (m0 : Has msg 0 (ek i))
    (m1 : Has msg 1185 (comDescrOf W d ek)) (m2 : Has msg (1196 + 1184 * (W d).N) (comDescrOf W d' ek')) (bp : Bnd priv 256)
    (hp : priv.toList = secretOf (Kem.keyGen seed).2 hedge ++ []) (s1 : hd.size = 608) (s2 : Bnd hd 256)
    (s3 : rd hd 1 = 3 ∧ rd hd 2 = 128 + i.val ∧ rd hd 3 = (W d').f ∧ rd hd 4 = (W d).f ∧ rd hd 5 = 0 ∧ rd hd 6 = 0 ∧ rd hd 7 = (Moulin.setOf inp).length ∧
      rd hd 8 = (W d).N ∧ rd hd 9 = 1 ∧ rd hd 10 = (Moulin.setOf inp ++ (List.range (W d).N).map (128 + ·)).idxOf (128 + i.val))
    (s4 : Has hd 16 (Moulin.setOf inp ++ (List.range (W d).N).map (128 + ·))) (s5 : rd hd 11 = 0 ∧ rd hd 12 = 0)
    (s6 : Has hd 336 (Moulin.head W d ++ [i.val])) (k1 : kt.toList = keyBytes k) (t1 : tk.toList = encTask (task w d d' inp k) (some (yAt inp 0)))
    (t2 : tk.size ≤ 3392 ∧ Bnd tk 256) {r : RAns K × SP} (hr : r = hello o (setup W h) (d, i) (task w d d' inp k) (some (yAt inp 0)) per sd
      (Kem.keyGen seed).1 (Kem.keyGen seed).2 hedge (keyAt .join ek ek') file) :
    r.2.i = newId i ∧ Opening W (setup W h) r.2 seed hedge (keyAt .join ek ek') file hd kt tk msg priv (1196 + 1184 * (W d).N + 11) 1196 := by
  obtain ⟨⟨c1, c2, c3, c4⟩, -, -, -, lt⟩ := C
  obtain ⟨f1, f2, f3, f4, -⟩ := h d
  obtain ⟨f1', f2', f3', f4', -⟩ := h d'
  have Pi : r.2.i = newId i := by rw [hr]; exact if_pos (by simp [task])
  have Ph : r.2.hd = task w d d' inp k := by rw [hr]; rfl
  have Pp : r.2.p = (d.val, i) := by rw [hr]; rfl
  have Pn : r.2.name = some (yAt inp 0) := by rw [hr]; rfl
  have vS : (toFin (Moulin.setOf inp)).map (·.val) = Moulin.setOf inp := toFin_val fun x hx => by have := c2 x hx; omega
  have lS : (toFin (Moulin.setOf inp)).length = (Moulin.setOf inp).length := List.length_map _
  have l128 := sorted_len c1 c2
  obtain ⟨u1, u2, u3⟩ := setup_f h d
  obtain ⟨u1', u2', u3'⟩ := setup_f h d'
  have H : PA.HeadOk (setup W h) (task w d d' inp k) := ⟨(List.pairwise_map (f := Fin.val) (R := (· < ·)) (l := toFin (Moulin.setOf inp))).1 (by rw [vS]; exact c1),
    fun j hj => u2' ▸ c2 _ (vS ▸ List.mem_map_of_mem hj), by show ((setup W h).com d').T ≤ (toFin (Moulin.setOf inp)).length; omega, nofun, nofun,
    fun _ => Nat.ne_of_lt lt⟩
  have ok : TaskOk (task w d d' inp k) := ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, wl, d'.isLt, d.isLt, by show (toFin (Moulin.setOf inp)).length < 256; omega,
    fun k' e => by cases e; exact hk⟩
  have notS : newId i ∉ ((setup W h).par (task w d d' inp k)).S := fun c => by
    have : 128 + i.val < 128 := (PA.par_ok H).S_old _ c
    omega
  have adm : Adm W (setup W h) r.2 := adm_of h Pp g.hi (Ph ▸ H) (Ph ▸ ok) (.inr (.inr ⟨by rw [Ph]; rfl, by rw [Ph]; rfl, Pi⟩))
    (fun _ => by rw [Ph, Pn]; exact ⟨rfl, rfl⟩) (fun c => by rw [Ph] at c; cases c) fun _ c => by rw [Ph, Pi] at c; exact absurd c notS
  have pv : ((setup W h).par (task w d d' inp k)).places.map (·.val) = Moulin.setOf inp ++ (List.range (W d).N).map (128 + ·) := by
    rw [places_val, if_pos (show (task w d d' inp k).kind = .reshare from rfl)]
    exact congr (congrArg _ vS) (congrArg (fun n => (List.range n).map (128 + ·)) u2)
  have kp : keyPlaces ((setup W h).par (task w d d' inp k)) (newId i) = ((setup W h).par (task w d d' inp k)).places.filter (· ≠ newId i) := if_neg notS
  have all : ∀ j ∈ ((setup W h).par (task w d d' inp k)).places, j ≠ newId i → j ∈ keyPlaces ((setup W h).par (task w d d' inp k)) (newId i) :=
    fun j hj ne => kp ▸ List.mem_filter.2 ⟨hj, by simpa using ne⟩
  obtain ⟨n1, n2⟩ := length_S (setup W h) (task w d d' inp k)
  rw [W_eq (t := task w d d' inp k) nofun] at n1
  rw [if_pos (show (task w d d' inp k).kind = .reshare from rfl)] at n2
  have me := adm.me
  refine ⟨Pi, adm, ?_, ⟨s3.2.2.2.2.2.2.2.2.1, s5⟩, by rw [Pp, ofNat_val]; exact s6, ?_, by rw [Ph, Pn]; exact ⟨t1, t2⟩, ⟨g.hs, g.hh⟩, ?_, ?_,
    fun y e => Pp ▸ (g.hf y e).1, ?_, ?_⟩ <;> rw [Ph] at * <;> try rw [Pi] at *
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, a10⟩ := s3
    exact ⟨me, s1, s2, ⟨a1, a2, a3.trans u1'.symm, a4.trans u1.symm, a5, a6, a7.trans (lS.symm.trans n1.symm), a8.trans (u2.symm.trans n2.symm),
      by rw [a10, idxOf_val, pv]; rfl⟩, pv ▸ s4⟩
  · obtain ⟨b1, b2, -⟩ := keyBytes_bytes k
    exact ⟨by rw [← length_toList', k1, b2 hk], Pf.bnd_of_bytes k1 b1, fun k' e => by cases e; exact k1⟩
  · refine ⟨bm, g.he ▸ m0, by omega, by decide, fun j hj => ?_⟩
    have hv : j.val ∈ Moulin.setOf inp ++ (List.range (W d).N).map (128 + ·) := pv ▸ List.mem_map_of_mem (List.mem_filter.1 (kp ▸ hj)).1
    rcases List.mem_append.1 hv with c | c
    · have := c2 _ c
      have e : keyAt .join ek ek' j = ek' j.val := by rw [keyAt, if_neg (by simp; omega), Nat.mod_eq_of_lt (by omega)]
      rw [e, ekOff, if_neg (by omega)]
      exact ⟨(g.h2 _ this).1, ((comDescr_at h g.h2).2.2 msg _ m2).2 _ this⟩
    · obtain ⟨z, hz, ez⟩ := List.mem_map.1 c
      have := List.mem_range.1 hz
      have e : keyAt .join ek ek' j = ek z := by rw [keyAt, if_pos (by simp; omega), show j.val % 128 = z by omega]
      rw [e, ekOff, if_pos (by omega), show j.val - 128 = z by omega]
      exact ⟨(g.h1 _ this).1, ((comDescr_at h g.h1).2.2 msg _ m1).2 _ this⟩
  · exact ⟨bp, none, hp, .inr ⟨rfl, all, fun _ => notS⟩⟩
  · exact fun j hj ne c => absurd (all j hj ne) c
  · exact fun _ c => absurd c notS
end Sj
end Threshold.JPf
