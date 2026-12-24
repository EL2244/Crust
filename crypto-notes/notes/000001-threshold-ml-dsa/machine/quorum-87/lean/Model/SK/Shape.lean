import Model.PE.Rounds
import Model.RO.RParty
namespace E2E.SK
open Lean.Grind MM MM.Pg Fields Classical E2E.RO
attribute [local irreducible] keygen keygenShape

def vl (v : Vec) : Nat := v.p.length + v.q.length
def hand (m : Msg) : Nat := ((List.finRange 256).map fun j => vl (m.plain j) + vl (m.kept j)).sum
def msz (m : Msg) : Nat := vl m.sum + vl m.ent + vl m.tell + vl m.give + hand m

theorem sum_flat {α : Type} (l : List α) (f : α → List Nat) : (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
theorem shape_sum (m : Inner) : m.shape.sum = msz m.1 + (m.2.map (·.2.length)).sum := by
  unfold Inner.shape msz hand vl
  generalize List.finRange 256 = l
  simp only [List.sum_append, sum_flat, List.sum_cons, List.sum_nil, Nat.add_zero]
theorem sum_le_filter {α : Type} (l : List α) (g : α → Nat) (p : α → Prop) [DecidablePred p] (a : Nat)
    (h : ∀ j, g j ≤ if p j then a else 0) : (l.map g).sum ≤ (l.filter fun j => p j).length * a := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have := h x
    by_cases c : p x
    · rw [if_pos c] at this
      rw [List.filter_cons_of_pos (by simpa using c), List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    · rw [if_neg c] at this
      rw [List.filter_cons_of_neg (by simpa using c), List.map_cons, List.sum_cons]; omega
theorem sum_in (L : List Id) (g : Id → Nat) (a : Nat) (h : ∀ j, g j ≤ if j ∈ L then a else 0) :
    ((List.finRange 256).map g).sum ≤ L.length * a :=
  Nat.le_trans (sum_le_filter _ g (· ∈ L) a h) (Nat.mul_le_mul_right _ (List.Nodup.length_le_of_subset
    ((List.nodup_finRange 256).sublist List.filter_sublist) fun _ hj => of_decide_eq_true (List.mem_filter.1 hj).2))
theorem msz_mk' (s e t g : Vec) (u) : msz ⟨s, e, fun _ => .nil, fun _ => .nil, t, u, g, []⟩ = vl s + vl e + vl t + vl g := by
  have : hand ⟨s, e, fun _ => .nil, fun _ => .nil, t, u, g, []⟩ ≤ ([] : List Id).length * 0 := sum_in [] _ 0 fun _ => Nat.zero_le _
  unfold msz; dsimp only; omega
theorem msz_mk (s e t : Vec) (u) : msz ⟨s, e, fun _ => .nil, fun _ => .nil, t, u, .nil, []⟩ = vl s + vl e + vl t := msz_mk' s e t .nil u
theorem mk_le {s e t : Vec} {u} {B : Nat} (h : vl s + vl e + vl t ≤ B) : msz ⟨s, e, fun _ => .nil, fun _ => .nil, t, u, .nil, []⟩ ≤ B :=
  msz_mk s e t u ▸ h
theorem mk_le' {s e t g : Vec} {u} {B : Nat} (h : vl s + vl e + vl t + vl g ≤ B) :
    msz ⟨s, e, fun _ => .nil, fun _ => .nil, t, u, g, []⟩ ≤ B := msz_mk' s e t g u ▸ h
theorem tab_length {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem pad_length {F : Type} [Field F] (st : Lab → Id → Id → Nat → F) (l G i) (v : List F) : (addPad st l G i v).length = v.length := by
  simp [addPad]
theorem take_length (b : Big) (n : Nat) : (b.take n).length = n := tab_length _ _
theorem c8 (e : EP) : (coords XP e).length = 12 := (tab_length _ _).trans spec_fields.1.1
theorem c16 (e : EQ) : (coords XQ e).length = 32 := (tab_length _ _).trans spec_fields.2.1.1
theorem c16' (e : EP') : (coords XP' e).length = 16 := (tab_length _ _).trans spec_fields.2.2.1.1
theorem c32' (e : EQ') : (coords XQ' e).length = 32 := (tab_length _ _).trans spec_fields.2.2.2.1.1
theorem flat_len {γ δ : Type} {l : List γ} {f : γ → List δ} {n : Nat} (H : ∀ x, (f x).length = n) :
    (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, H, List.length_cons, Nat.succ_mul]; omega

structure Small (R : Par) : Prop where
  f : 1 ≤ R.f
  lo : 2 * R.f + 1 ≤ R.S.length
  S : R.S.length ≤ 128
  N : R.N.length ≤ 128
  K : R.kind = .batch → R.K = 32
  m : R.kind = .batch → R.places.length ≤ 128
theorem Small.alone {R : Par} (h : Small R) (i : Id) : Small (alone R i) := ⟨h.f, h.lo, h.S, h.N, h.K, h.m⟩
theorem Small.task {R : Par} (h : Small R) (b : R.kind = .batch) : R.task.m ≤ 128 := by
  unfold Par.task; split
  · exact h.m b
  · decide

section
variable {R : Par} (h : Small R)
include h
omit h in
theorem round_le (cs : List Common) (r : Nat) : ((R.rounds cs).getD r []).length ≤ 2300000 := by
  have a : ((R.rounds cs).getD r []).length ≤ (R.rounds cs).flatten.length := by
    rw [List.getD_eq_getElem?_getD]
    cases x : (R.rounds cs)[r]? with
    | none => exact Nat.zero_le _
    | some l => exact (List.sublist_flatten_of_mem (List.mem_of_getElem? x)).length_le
  refine Nat.le_trans a ?_
  have h1 := ((good_keygen realC).log (R.zp cs)).1
  have e1 : (R.rounds cs).flatten = (keygen realC).log (R.zp cs) := PE.rounds_log R cs
  rw [e1, ← List.length_map (f := Ent.sh), h1, keygen_counts.2.1]; decide
omit h in
theorem le_ite {c : Prop} [Decidable c] {a b : Msg} {B : Nat} (ha : c → msz a ≤ B) (hb : ¬ c → msz b ≤ B) :
    msz (if c then a else b) ≤ B := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
omit h in
theorem vl_ite {c : Prop} [Decidable c] {a b : Vec} {B : Nat} (ha : c → vl a ≤ B) (hb : ¬ c → vl b ≤ B) :
    vl (if c then a else b) ≤ B := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
omit h in
theorem gate_le (i cs s u) : vl (R.gate i cs s u) ≤ 92 := by
  unfold Par.gate vl
  dsimp only
  rw [List.length_append, c8, c16]
  split
  · simp only [List.length_append, c8]; omega
  · simp
attribute [local irreducible] Par.rounds Par.gate Par.dealMsg Par.log Par.shP Par.shQ Par.M2 Par.k in
theorem sendKB_le (v : View) (i : Id) {tr : List Reply} (ne : tr ≠ []) : msz (R.sendKB v i tr) ≤ 2600000 := by
  have z : vl Vec.nil = 0 := rfl
  have n2 : R.M2 = 338 := by unfold Par.M2; rfl
  unfold Par.sendKB
  dsimp only
  refine le_ite (fun e => absurd (List.eq_nil_of_length_eq_zero e) ne) fun _ => le_ite (fun _ => mk_le ?_) fun _ =>
    le_ite (fun _ => mk_le ?_) fun _ =>
    le_ite (fun _ => mk_le (by omega)) fun _ => le_ite (fun _ => mk_le ?_) fun _ => le_ite (fun _ => mk_le ?_) fun _ =>
    le_ite (fun _ => mk_le ?_) fun _ => le_ite (fun _ => mk_le ?_) fun _ => le_ite (fun _ => mk_le ?_) fun _ => mk_le (by omega)
  · have := gate_le (R := R) i (tr.map (·.com)) (R.shP v i tr) (R.shQ v i tr); omega
  · refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (vl_ite (B := 2300000) (fun _ => ?_) fun _ => Nat.zero_le _) _)
      (vl_ite (B := 250000) (fun c => vl_ite (fun _ => ?_) fun _ => vl_ite (fun _ => ?_) fun _ => Nat.zero_le _) fun _ => Nat.zero_le _))
      (by omega)
    · have a := round_le (R := R) (tr.map (·.com)) ((tr.map (·.com)).length - 1)
      unfold vl Par.reveal
      dsimp only
      rw [pad_length, List.length_map]; exact a
    · have k := h.K c
      unfold vl Par.rounding; dsimp only; rw [tab_length, List.length_nil]; omega
    · unfold vl Par.audit; dsimp only; rw [tab_length, tab_length]; omega
  · rw [z]; unfold vl; dsimp only; rw [c8, tab_length]; omega
  · rw [z]; unfold vl; dsimp only
    rw [pad_length, flat_len (n := 12) fun _ => c8 _]
    unfold Par.pts1; simp only [List.length_append, tab_length, List.length_nil]; omega
  · rw [z]; unfold vl; dsimp only; rw [c8]; simp
  · rw [z]; unfold vl; dsimp only
    rw [pad_length, flat_len (n := 12) fun _ => c8 _]
    unfold Par.pts2; simp only [List.length_cons, tab_length, List.length_nil]; omega
  · rw [z]; unfold vl; dsimp only; rw [c8]; simp
omit h in
attribute [local irreducible] Par.dealMsg Par.shP Par.shQ in
theorem sendR_le (v : View) (key : Vec) (i : Id) {tr : List Reply} (ne : tr ≠ []) : msz (R.sendR v key i tr) ≤ 2600000 := by
  have z : vl Vec.nil = 0 := rfl
  unfold Par.sendR
  dsimp only
  refine le_ite (fun _ => mk_le ?_) fun _ => le_ite (fun _ => mk_le (by omega)) fun _ =>
    le_ite (fun e => absurd (List.eq_nil_of_length_eq_zero e) ne) fun _ =>
    le_ite (fun _ => mk_le ?_) fun _ => le_ite (fun _ => mk_le ?_) fun _ => mk_le (by omega)
  · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (vl_ite (B := 48) (fun _ => ?_) fun _ => ?_) _) _) (by omega) <;>
      (unfold vl; dsimp only; rw [c16', c32']; omega)
  · rw [z]; unfold vl; dsimp only; rw [pad_length, pad_length, tab_length, tab_length]; omega
  · rw [z]; unfold vl; dsimp only; rw [tab_length, tab_length]; omega
omit h in
attribute [local irreducible] Par.lay Par.task in
theorem gateP_le (i cs a b u) : vl (R.gateP i cs a b u) ≤ 116 := by
  unfold Par.gateP vl
  dsimp only
  split
  · simp only [List.length_append, c8, c16]; omega
  · simp only [List.length_append, c8, List.length_nil]; omega
omit h in
theorem fold_len (cs i x y z) : (R.foldTerm cs i x y z).length = 12 := c8 _
attribute [local irreducible] Par.lay Par.task Par.gateP Par.foldTerm Par.onS Par.onW Par.onQ Par.opening Par.zAt Par.pDeal Par.rowP
  Index.Task.M1 Index.Task.M2 Par.pDraw in
theorem sendP_le (b : R.kind = .batch) (v : View) (i : Id) {tr : List Reply} (ne : tr ≠ []) : msz (R.sendP v i tr) ≤ 2600000 := by
  have z : vl Vec.nil = 0 := rfl
  have t1 := h.task b
  obtain ⟨_, _, _, hc, hG, hK, hKc, hb, _⟩ := R.task.sizes t1
  have hM := R.task.M2_le t1
  have hM1 := R.task.M1_eq
  have cn : ∀ n, R.task.cnt n ≤ 1500000 := fun n => by
    unfold Index.Task.cnt; split <;> (try simp only [Index.Task.zr, Index.Task.R]) <;> omega
  unfold Par.sendP
  dsimp only
  refine le_ite (fun e => absurd (List.eq_nil_of_length_eq_zero e) ne) fun _ => le_ite (fun _ => mk_le' ?_) fun _ =>
    le_ite (fun _ => mk_le ?_) fun _ => le_ite (fun _ => mk_le ?_) fun _ => le_ite (fun _ => mk_le ?_) fun _ =>
    le_ite (fun _ => mk_le (by omega)) fun _ => le_ite (fun _ => mk_le ?_) fun _ => le_ite (fun _ => mk_le ?_) fun _ =>
    le_ite (fun _ => mk_le ?_) fun _ => mk_le (by omega)
  · refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (vl_ite (B := 30000) (fun _ => ?_) fun _ => Nat.zero_le _) _)
      (vl_ite (B := 200000) (fun _ => ?_) fun _ => vl_ite (fun _ => ?_) fun _ => Nat.zero_le _)) (show _ ≤ 1500000 from ?_)) (by omega)
    · unfold vl; dsimp only; rw [pad_length, tab_length, List.length_nil]; omega
    · unfold vl; dsimp only; rw [tab_length, List.length_nil]; omega
    · unfold vl; dsimp only; rw [tab_length, tab_length]; omega
    · unfold vl Par.gives; dsimp only; rw [tab_length]; exact cn _
  · rw [z]; unfold vl; dsimp only
    rw [pad_length, flat_len (n := 12) fun _ => fold_len ..]
    simp only [tab_length, List.length_nil]; omega
  · rw [z]; unfold vl; dsimp only
    rw [pad_length, flat_len (n := 12) fun _ => fold_len ..]
    simp only [List.length_cons, tab_length, List.length_nil]; omega
  · have := gateP_le (R := R) i (tr.map (·.com)) (R.onS v i tr) (R.onW v i tr) (R.onQ v i tr); omega
  · rw [z]; unfold vl; simp only [List.length_append, tab_length]; omega
  · rw [z]; unfold vl; simp only [tab_length, List.length_nil]; omega
  · rw [z]; unfold vl; simp only [tab_length, List.length_nil]; omega
theorem send_le (v : View) (key : Vec) (i : Id) {tr : List Reply} (ne : tr ≠ []) : msz (R.send v key i tr) ≤ 2600000 :=
  le_ite (fun _ => sendR_le v key i ne) fun _ => le_ite (fun p => sendP_le h p.1 v i ne) fun _ => sendKB_le h v i ne
end
theorem seeds_ite {c : Prop} [Decidable c] {a b : Msg} {Q : Prop} (ha : a.seeds ≠ [] → Q) (hb : b.seeds ≠ [] → Q) :
    (if c then a else b).seeds ≠ [] → Q := by
  split
  · exact ha
  · exact hb
attribute [local irreducible] Par.rounds Par.gate Par.log Par.shP Par.shQ Par.M2 Par.k Par.draw Par.pDraw Par.task Par.lay in
theorem send_seeds (R : Par) (v : View) (key : Vec) (i : Id) (tr : List Reply) :
    (R.send v key i tr).seeds ≠ [] → R.kind = .batch ∧ i ∈ R.D := by
  have a : (R.sendR v key i tr).seeds ≠ [] → R.kind = .batch ∧ i ∈ R.D := by
    unfold Par.sendR
    dsimp only
    repeat' with_reducible apply seeds_ite
    all_goals exact fun n => absurd rfl n
  have b : (R.sendKB v i tr).seeds ≠ [] → R.kind = .batch ∧ i ∈ R.D := by
    unfold Par.sendKB
    dsimp only
    repeat' with_reducible apply seeds_ite
    all_goals first
      | exact fun n => absurd rfl n
      | exact fun n => Classical.byContradiction fun nq => n (if_neg fun x => nq ⟨x.1, x.2.2⟩)
  have c : (R.sendP v i tr).seeds ≠ [] → i ∈ R.D := by
    unfold Par.sendP
    dsimp only
    repeat' with_reducible apply seeds_ite
    all_goals first
      | exact fun n => absurd rfl n
      | exact fun n => Classical.byContradiction fun nq => n (if_neg fun x => nq x.2)
  unfold Par.send
  by_cases k : R.kind = .reshare
  · rw [if_pos k]; exact a
  · rw [if_neg k]
    by_cases p : R.pk
    · rw [if_pos p]; exact fun n => ⟨p.1, c n⟩
    · rw [if_neg p]; exact b
theorem draw_spec (R : Par) (cs : List Common) : (R.draw cs).1.length ≤ R.K ∧ ∀ c ∈ (R.draw cs).1, c < 2 * R.K := by
  unfold Par.draw
  split
  · split
    · next c => exact ⟨Nat.le_of_eq c.2.1, c.2.2.1⟩
    · exact ⟨Nat.zero_le _, fun _ x => nomatch x⟩
  · exact ⟨Nat.zero_le _, fun _ x => nomatch x⟩
theorem pDraw_spec (R : Par) (cs : List Common) : (R.pDraw cs).1.length ≤ R.task.Ka ∧ ∀ c ∈ (R.pDraw cs).1, c < R.task.Kc := by
  unfold Par.pDraw
  repeat' split
  · next c => exact ⟨Nat.le_of_eq c.2.1, c.2.2.1⟩
  all_goals exact ⟨Nat.zero_le _, fun _ x => nomatch x⟩
theorem pairs_le {R : Par} (h : R.K ≤ 32) : nAud R ≤ 32 ∧ nPairs R ≤ 64 := by
  have := R.task.hk
  unfold nAud nPairs Index.Task.Kc Index.Task.Ka Index.Task.K
  split <;> omega
theorem aud_spec (R : Par) (cs : List Common) : (audOf R cs).length ≤ nAud R ∧ ∀ c ∈ audOf R cs, c < nPairs R := by
  unfold audOf nAud nPairs
  by_cases p : R.pk
  · simp only [if_pos p]; exact pDraw_spec R cs
  · simp only [if_neg p]; exact draw_spec R cs
theorem W_prefix (hd : Head) : hd.W <+: hd.S := by
  unfold Head.W; split
  · exact List.take_prefix _ _
  · exact List.prefix_refl _
theorem W_eq {hd : Head} (h : hd.kind ≠ .batch) : hd.W = hd.S := if_neg fun x => h x.1
theorem S_eq (U : Setup) {hd : Head} (h : hd.kind ≠ .batch) : (U.par hd).S = hd.S.map oldId := congrArg (List.map oldId) (W_eq h)
theorem places_old (U : Setup) {hd : Head} (h : hd.kind ≠ .reshare) : (U.par hd).places = hd.S.map oldId := by
  have eN : (U.par hd).N = (hd.S.drop hd.W.length).map oldId := if_neg h
  have eS : (U.par hd).S = hd.W.map oldId := rfl
  rw [Par.places, eN, eS, ← List.map_append, List.prefix_iff_eq_append.1 (W_prefix hd)]
theorem S_old (U : Setup) (hd : Head) : (U.par hd).S ⊆ hd.S.map oldId := List.map_subset _ (W_prefix hd).subset
theorem conv_le (R : Par) (v : View) (i : Id) (o : Sec) : vl (R.conv v i o) ≤ 7852 := by
  unfold Par.conv
  refine vl_ite (fun _ => ?_) fun _ => Nat.zero_le _
  unfold vl; dsimp only; rw [pad_length, pad_length, tab_length, tab_length]; omega
theorem seed_len (E o key) : vl (form E o key .seed) = 12 := by simp [vl, form, tab]
theorem load_len (E o key ρ n) : vl (form E o key (.load ρ n)) = 3840 + n * 2048 := by
  unfold vl form; dsimp only; rw [tab_length, flat_len (n := 2048) fun _ => tab_length _ _, List.length_range]
theorem psi_len (E o key I M) : vl (form E o key (.psi I M)) = 10 := by simp [vl, form, tab]
theorem tz_len (E o key ρ d) : vl (form E o key (.tz ρ d)) = 2048 := by simp [vl, form, tab]
theorem tee_len (E o key V) : vl (form E o key (.tee V)) = 174 := by simp [vl, form, tab]
theorem groups_le (f n : Nat) : MM.Share.groups f n ≤ n := by
  unfold MM.Share.groups
  cases n with
  | zero => rw [Nat.zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self f)]; exact Nat.le_refl _
  | succ n =>
    refine Nat.div_le_of_le_mul ?_
    have : n ≤ (f + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos f)
    rw [Nat.mul_succ]; omega
theorem valV_len (G e) (a b : Nat) : vl (valV G e (a, b)) = a + b := by simp [vl, valV, tab]
theorem enc_le (cd : Codec) {m : Inner} {n : Nat} (h : msz m.1 + (m.2.map (·.2.length)).sum ≤ 3000000) (hn : n ≤ 400) :
    64 + 64 * n + (cd.enc m).length ≤ 2 ^ 25 := by
  have := cd.len_le m.shape
  rw [cd.len_eq, shape_sum] at *; omega

end E2E.SK
