import Moulin.Counted.Form
import Moulin.Counted.Kept.SoundValue
import MoulinMajority.Counted.Kept.Proof.Form
import MoulinMajority.Counted.Proof.Forgery.AnsLayEnd
import MoulinMajority.Counted.Proof.Programs.AnsPick
open Cost Cost.Kept MoulinMajority.Counted.Forgery
noncomputable section
set_option exponentiation.threshold 2100
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy MoulinMajority.Counted.Forgery.Ans
open Cost.Data (code)
open Cost.Kept (Table value poly)
open MoulinMajority.Counted.Programs.Ans (dispatch above)
variable {E : Library} {w w' : Kept.Table} {G : Setup}

section
variable {b c c' a₀ a₁ a₂ a₃ a₄ : Code} {u s : Val}
theorem val_id : value E w .id = some := rfl
theorem val_fst : value E w .fst = fun v => some v.fst := rfl
theorem val_snd : value E w .snd = fun v => some v.snd := rfl
theorem val_num (n : ℕ) : value E w (.num n) = fun _ => some (num n) := rfl
theorem val_op (o : Cost.Op) : value E w (.op o) = fun v => some (o.run v.fst v.snd).1 := rfl
theorem val_ask : value E w .ask = fun v => w (.inl v) := funext fun _ => Sound.value_ask
theorem val_keep (j : ℕ) : value E w (.keep j) = fun v => w (.inr (j, v)) := funext fun _ => Sound.value_keep j
theorem val_comp : value E w (.comp c c') = fun v => (value E w c' v).bind (value E w c) := funext fun _ => Sound.value_comp
theorem val_pair : value E w (.pair c c') = fun v => (value E w c v).bind fun x => (value E w c' v).map (pair x) :=
  funext fun _ => Sound.value_pair
theorem val_ite : value E w (.ite b c c') = fun v => (value E w b v).bind fun x => if x = num 0 then value E w c' v else value E w c v :=
  funext fun _ => Sound.value_ite
theorem fst_pair (a b : Val) : (pair a b).fst = a := rfl
theorem snd_pair (a b : Val) : (pair a b).snd = b := rfl
theorem nat_num (n : ℕ) : (num n).nat = n := rfl
def calm : Code → Bool
  | .id | .fst | .snd | .num _ | .op _ => true | .pair f g | .comp f g => calm f && calm g | .ite c f g => calm c && calm f && calm g | _ => false
theorem val_calm : ∀ {c : Code}, calm c → value E w c = value E w' c
  | .id, _ | .fst, _ | .snd, _ | .num _, _ | .op _, _ => rfl
  | .pair f g, h => by rw [calm, Bool.and_eq_true] at h; rw [val_pair, val_pair, val_calm h.1, val_calm h.2]
  | .comp f g, h => by rw [calm, Bool.and_eq_true] at h; rw [val_comp, val_comp, val_calm h.1, val_calm h.2]
  | .ite c f g, h => by
    rw [calm, Bool.and_eq_true, Bool.and_eq_true] at h; rw [val_ite, val_ite, val_calm h.1.1, val_calm h.1.2, val_calm h.2]
theorem val_above (i k : ℕ) : value E w (Programs.Ans.above k) (pair (pair (num i) u) s) = some (num (i - k)) := rfl
theorem dispatch_h : value E w (dispatch a₀ a₁ a₂ a₃ a₄) (pair (pair (num 9) u) s) = value E w a₀ (pair (pair (num 9) u) s) := by
  simp [val_ite, val_above]
theorem dispatch_hash : value E w (dispatch a₀ a₁ a₂ a₃ a₄) (pair (pair (num 11) u) s) = value E w a₂ (pair (pair (num 11) u) s) := by
  simp [val_ite, val_above]
theorem dispatch_g : value E w (dispatch a₀ a₁ a₂ a₃ a₄) (pair (pair (num 12) u) s) = value E w a₃ (pair (pair (num 12) u) s) := by
  simp [val_ite, val_above]
theorem dispatch_prf : value E w (dispatch a₀ a₁ a₂ a₃ a₄) (pair (pair (num 13) u) s) = value E w a₄ (pair (pair (num 13) u) s) := by
  simp [val_ite, val_above]
end

section
variable {v : Val} {x y z : ℕ}
theorem pack_ne (u : Bytes) : Cost.pack u ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.size_pos.1 (by rw [size_pack]; omega))
theorem calls_h (h : (v, x, y, z) ∈ callsOf G 0) : x = 0 ∧ y = 0 ∧ v = pair (num 9) (num z) ∧ ∃ u, z = Cost.pack u := by
  obtain ⟨c, e, q⟩ := h; cases c <;> cases e; cases q; exact ⟨rfl, rfl, rfl, _, rfl⟩
theorem calls_hash (h : (v, x, y, z) ∈ callsOf G 2) : x = 0 ∧ y = 0 ∧ v = pair (num 11) (num z) ∧ ∃ u, z = Cost.pack u := by
  obtain ⟨c, e, q⟩ := h; cases c <;> cases e; cases q; exact ⟨rfl, rfl, rfl, _, rfl⟩
theorem calls_g (h : (v, x, y, z) ∈ callsOf G 3) :
    x = 0 ∧ v = pair (num 12) (pair (num y) (num z)) ∧ ∃ u u', y = Cost.pack u ∧ z = Cost.pack u' := by
  obtain ⟨c, e, q⟩ := h; cases c <;> cases e; cases q; exact ⟨rfl, rfl, _, _, rfl, rfl⟩
theorem calls_prf (h : (v, x, y, z) ∈ callsOf G 4) :
    v = pair (num 13) (pair (num x) (pair (num y) (num z))) ∧ ∃ u u' u'', x = Cost.pack u ∧ y = Cost.pack u' ∧ z = Cost.pack u'' := by
  obtain ⟨c, e, q⟩ := h; cases c <;> cases e; cases q; exact ⟨rfl, _, _, _, rfl, rfl, rfl⟩
end

section
variable {T k q t : Val} {x y z b m n : ℕ} {Λ : ℕ → ℕ} {l : ℕ}
theorem through_16 : through T x y b m Λ w (.inr (16, pair (num n) k)) = (stacked (Λ n) m k).bind fun k => w (.inl k) := rfl
theorem through_17 : through T x y b m Λ w (.inr (17, pair (num n) k)) =
    ((grown x y (Λ n / 2 ^ (1088 * (n - b))) (m - (n - b)) k).filter (·.size ≤ keyBits)).map fun k => T.get k.path := rfl
theorem through_18 : through T x y b m Λ w (.inr (18, pair (num n) (pair k q))) =
    (grown x y (Λ n / 2 ^ (1088 * (n - b))) (m - (n - b)) k).bind fun k => w (.inr (1, pair k q)) := rfl
theorem through_read {k' : Val} (h : grown x y (Λ b) m k = some k') (s : k'.size ≤ keyBits) :
    through T x y b m Λ w (.inr (17, pair (num b) k)) = some (T.get k'.path) := by
  simp [through_17, h, Option.filter, s]
theorem through_call {k' : Val} (h : grown x y (Λ b) m k = some k') :
    through T x y b m Λ w (.inr (18, pair (num b) (pair k q))) = w (.inr (1, pair k' q)) := by simp [through_18, h]
theorem stacked_top (h : z ≠ 0) : stacked (z % 2 ^ (1088 * blocks z)) (blocks z) (num (top z)) = some (num z) := by
  rw [stacked_num (top_ne h), low_top]
theorem through_below (h : z ≠ 0) (e : Λ n = z % 2 ^ (1088 * blocks z)) :
    through T x y b (blocks z) Λ w (.inr (16, pair (num n) (num (top z)))) = w (.inl (num z)) := by rw [through_16, e, stacked_top h]; rfl
theorem grown_num : grown 0 0 l n (num z) = stacked l n (num z) := rfl
theorem grown_two : grown 0 0 l n (pair t (num z)) = (stacked l n (num z)).map (pair t) := rfl
theorem grown_four {u v : ℕ} {u' v' k' : Val} (h : headed x u = some u') (h' : headed y v = some v') (h'' : stacked l n k = some k') :
    grown x y l n (pair t (pair (num u) (pair (num v) k))) = some (pair t (pair u' (pair v' k'))) := by
  rw [grown, h, h', h'']; rfl
theorem grown_tops (h : z ≠ 0) : grown x y (z % 2 ^ (1088 * blocks z)) (blocks z) (pair t (pair (num (top x)) (pair (num (top y)) (num (top z))))) =
    some (pair t (pair (num x) (pair (num y) (num z)))) := grown_four (headed_top x) (headed_top y) (stacked_top h)
theorem top_zero : top 0 = 0 := rfl
end

abbrev wires : Code := .comp .snd .fst
def spread : ℕ → Code | 0 => .num 0 | r + 1 => .pair wires (spread r)
abbrev hand (k : Code) (r : ℕ) : Code := .pair k (spread r)
abbrev pass (r : ℕ) : Code := hand (.num 0) r
def copies (v : Val) : ℕ → Val | 0 => num 0 | r + 1 => pair v (copies v r)
def blockAt (z m : ℕ) : ℕ := z / 2 ^ (1088 * m) % 2 ^ 1088
abbrev stepIn (m : ℕ) (c : Shape) : Shape := .node (.node (.known (num m)) (.bits 1088)) (.node c (.known (num 0)))
abbrev endShape (x y z : ℕ) (c S : Shape) : Shape := .node (.node (.known (pair (num x.size) (pair (num y.size) (num z.size))))
  (.node (.bits (top x).size) (.node (.bits (top y).size) (.bits (top z).size)))) (.node c S)
abbrev endIn (x y z : ℕ) (c s : Val) : Val := pair (pair (pair (num x.size) (pair (num y.size) (num z.size)))
  (pair (num (top x)) (pair (num (top y)) (num (top z))))) (pair c s)
abbrev endAb (i j k : ℕ) (X Y Z C S : Ab') : Ab' := node (node (kn (pair (num i) (pair (num j) (num k)))) (node X (node Y Z))) (node C S)
abbrev sizeY : Code := .comp .fst (.comp .snd (.comp .fst .fst))
abbrev sizeZ : Code := .comp .snd (.comp .snd (.comp .fst .fst))
abbrev tops : Code := .comp .snd .fst
abbrev topY : Code := .comp .fst (.comp .snd tops)
abbrev topZ : Code := .comp .snd (.comp .snd tops)
abbrev carried : Code := .comp .fst .snd
section
variable {L : Lent} {a g i i' r n : ℕ} {u t τ φ : Shape} {v s : Val} {k : Code} {C : Chain} {below : Bool}
theorem val_spread : ∀ r, value E w (spread r) v = some (copies v.fst.snd r)
  | 0 => rfl | r + 1 => by rw [spread, val_pair]; simp only [val_spread r]; rfl
theorem copies_at : ∀ {r i : ℕ}, i < r → (snd^[i] (copies v r)).fst = v
  | _ + 1, 0, _ => rfl | _ + 1, i + 1, h => copies_at (i := i) (by omega)
theorem kept_hand (h : C.step = hand k C.r) (z : ℕ) (κ : ℕ → Val) (h0 : κ 0 = num 0)
    (hk : ∀ m w, value E w k (pair (pair (num m) (num (blockAt z m))) (pair (κ m) s)) = some (κ (m + 1))) :
    ∀ m, ∃ Λ, C.kept E w z s m = some (κ m, Λ) ∧ ∀ i < C.r, Λ i = z % 2 ^ (1088 * m)
  | 0 => ⟨0, h0 ▸ rfl, fun _ _ => by simp [Nat.mod_one]⟩
  | m + 1 => by
    obtain ⟨Λ, e, l⟩ := kept_hand h z κ h0 hk m
    have q := hk m (Cost.Kept.through m Λ w)
    refine ⟨_, by rw [Chain.kept, e, Option.bind_some, h, val_pair]; simp only [blockAt] at q; simp only [q, val_spread]; rfl, fun i hi => ?_⟩
    change Λ i + 2 ^ (1088 * m) * ((snd^[i] (copies _ C.r)).fst.nat % 2 ^ 1088) = _
    rw [copies_at hi, l i hi]
    change z % 2 ^ (1088 * m) + 2 ^ (1088 * m) * (z / 2 ^ (1088 * m) % 2 ^ 1088 % 2 ^ 1088) = z % 2 ^ (1088 * (m + 1))
    rw [Nat.mod_mod, Nat.mul_succ, pow_add, Nat.mod_mul]
theorem flows_wires {u' : Shape} : Flows L a g wires (.node (.node u u') t) u' fun _ => 3 := flows_fst.comp flows_snd
theorem spread_laid : ∀ r, ∃ o, Flows L a g (spread r) (.node (.node u (.bits 1088)) t) o (fun _ => 1 + 4 * r) ∧ (r ≠ 0 → o.value = none)
  | 0 => ⟨_, flows_num 0, nofun⟩
  | r + 1 => let ⟨o, h, _⟩ := spread_laid r; ⟨_, (flows_wires.pair h).le fun _ => by omega, fun _ => rfl⟩
variable {M : Reduction} {X : Set (Val × ℕ × ℕ × ℕ)} {P : Kept.Table → Prop} {n' : ℕ → ℕ → Need → ℕ}
theorem chained_hand (h : C.step = hand k C.r) (hr : C.r ≠ 0) (tab : Flows bare a g C.tab (φ.fill s) τ fun _ => i)
    (c : ℕ → Shape) (κ : ℕ → ℕ → Val) (c0 : c 0 = nought') (κ0 : ∀ z, κ z 0 = num 0) (cs : ∀ m, (c m).whole ≤ 1200)
    (ck : ∀ m, Flows bare a g k (stepIn m (c m)) (c (m + 1)) fun _ => i')
    (hk : ∀ z m w, value E w k (pair (pair (num m) (num (blockAt z m))) (pair (κ z m) (num 0))) = some (κ z (m + 1)))
    (hn : i' + 2 + 4 * C.r + C.r * (g + 1600) ≤ n)
    (laidEnd : ∀ v x y z, (v, x, y, z) ∈ X → blocks x + blocks y + blocks z ≠ 0 →
      ∃ r ∈ lay (lanes below a C.b C.r τ) a g C.fin (endShape x y z (c (blocks z)) (φ.fill s)),
        ∀ d, r.pre + (r.back d).1 + i ≤ n' ((top x).size + (top y).size + (top z).size) (x.size + y.size + z.size) d)
    (link : ∀ v x y z, (v, x, y, z) ∈ X → blocks x + blocks y + blocks z ≠ 0 → ∀ w Λ, P w → (∀ i < C.r, Λ i = z % 2 ^ (1088 * blocks z)) →
      value E (through (τ.value.getD (num 0)) x y C.b (blocks z) Λ w) C.fin (endIn x y z (κ z (blocks z)) s) = value E w M.ans (pair v s)) :
    Chained below a g E C P M φ X n n' s := by
  obtain ⟨o, o1, rfl, o3⟩ := tab
  have o4 : o.pre ≤ i := le_of_add_le_left (o3 .none)
  refine ⟨o, o1, c, c0, fun m => ⟨cs m, ?_⟩, fun v x y z hv => ?_⟩
  · obtain ⟨q, h1, h2⟩ := spread_laid (L := bare) (a := a) (g := g) (u := .known (num m)) (t := .node (c m) (.known (num 0))) C.r
    obtain ⟨x, e1, e2, e3⟩ := (ck m).pair h1
    refine ⟨x, h ▸ e1, ?_, by have := e3 .all; dsimp only at *; omega⟩
    rw [e2]; cases q <;> first | (cases c (m + 1) <;> rfl) | cases h2 hr
  · intro m ℓ hm
    obtain ⟨r, r1, r2⟩ := laidEnd v x y z hv hm
    refine ⟨⟨r, r1, fun d => by have := r2 d; omega⟩, fun w hw => ?_⟩
    obtain ⟨Λ, e, l⟩ := kept_hand (E := E) (w := fun _ => none) h z (κ z) (κ0 z) (hk z) m
    exact ⟨_, e, link v x y z hv hm w Λ hw l⟩
theorem chained_pass (h : C.step = pass C.r) (hr : C.r ≠ 0) (tab : Flows bare a g C.tab (φ.fill s) τ fun _ => i)
    (hn : 3 + 4 * C.r + C.r * (g + 1600) ≤ n)
    (laidEnd : ∀ v x y z, (v, x, y, z) ∈ X → blocks x + blocks y + blocks z ≠ 0 →
      ∃ r ∈ lay (lanes below a C.b C.r τ) a g C.fin (endShape x y z nought' (φ.fill s)),
        ∀ d, r.pre + (r.back d).1 + i ≤ n' ((top x).size + (top y).size + (top z).size) (x.size + y.size + z.size) d)
    (link : ∀ v x y z, (v, x, y, z) ∈ X → blocks x + blocks y + blocks z ≠ 0 → ∀ w Λ, P w → (∀ i < C.r, Λ i = z % 2 ^ (1088 * blocks z)) →
      value E (through (τ.value.getD (num 0)) x y C.b (blocks z) Λ w) C.fin (endIn x y z (num 0) s) = value E w M.ans (pair v s)) :
    Chained below a g E C P M φ X n n' s :=
  chained_hand h hr tab (fun _ => nought') (fun _ _ => num 0) rfl (fun _ => rfl) (fun _ => by decide) (fun _ => flows_num 0)
    (fun _ _ _ => rfl) (by omega) laidEnd link
theorem end_has {x y z : ℕ} {X Y Z K S : Ab'} {c : Shape} (hx : X.Has (.bits (top x).size)) (hy : Y.Has (.bits (top y).size))
    (hz : Z.Has (.bits (top z).size)) (hc : K.Has c) (hs : S.Has t) : (endAb x.size y.size z.size X Y Z K S).Has (endShape x y z c t) :=
  ⟨trivial, ⟨trivial, rfl, trivial, hx, trivial, hy, hz⟩, trivial, hc, hs⟩
theorem top_none : zero.Has (.bits (top 0).size) := rfl
end

section
variable {L : Lent} {a g b b' e i j k m m' r s w w' z : ℕ} {A B K N X Y : Ab'} {c c' c'' : Code} {τ : Shape} {T : Val} {low : Bool}
  {f f' q q' h p p' : ℕ → ℕ}
theorem Tot.le (H : Tot L a g c A w s f q p) (u : ∀ n, f n ≤ f' n ∧ q n ≤ q' n ∧ p n ≤ p' n) : Tot L a g c A w s f' q' p' :=
  let ⟨F, N, h1, h2⟩ := H
  ⟨F, N, h1, fun d n l => (h2 d n l).trans (add_le_add (add_le_add (u n).1 (Nat.mul_le_mul_left g (u n).2.1)) (Nat.mul_le_mul_right a (u n).2.2))⟩
theorem lz_paid {o : Option ℕ} {u : Shape} {Φ Q : Need → ℕ} (hc : ∀ t, lay L a g c t = called L g o t) [Wire' K r] [Txt' K k] [hz : Siz K z]
    (hu : B.Has u) (out : ∀ t, K.Has t → L.out o t = some u ∧ ∀ d D : Need, d.Le' D → L.fee o t u d ≤ Φ D ∧ L.squeeze o t u d ≤ Q D) :
    Lz' L a g c K B (fun D => D.gate' (r + k + Φ D + g * ((z - 1) / 1088 + max 1 (Q D))) + 1) (ask' · .all) := ⟨fun t p => by
  rw [hc, called, (out t p).1]
  refine good_laid' hu (fun _ => by omega) fun d D le nz _ => ⟨?_, ask_le' le nz trivial⟩
  have a1 := has_whole p; have a3 := (has_text p).2.trans hz.out; have a4 := (out t p).2 d D le
  have := gate_le' le nz (show t.whole + L.fee o t u d + g * ((t.size - 1) / 1088 + max 1 (L.squeeze o t u d)) ≤
    r + k + Φ D + g * ((z - 1) / 1088 + max 1 (Q D)) from add_le_add (add_le_add a1 a4.1) (Nat.mul_le_mul_left g (by omega)))
  dsimp only; omega⟩
theorem word_facts {d D : Need} (le : d.Le' D) : (Shape.bits w).reads d ≤ D.cut (w + 1) + 1 ∧ squeezed 0 (.bits w) d ≤ (D.cut (w + 1) + 1086) / 1088 := by
  have := cut_le' le (le_refl (w + 1)); have := reads_word w d
  simp only [squeezed, width_word]; omega
def paid (n x : ℕ) : ℕ := if n = 0 then 0 else x
theorem paid_le (n x : ℕ) : paid n x ≤ x := by unfold paid; split_ifs <;> omega
theorem nz_paid (H : Gt' L a g c' X K m) (call : Lz' L a g c K (reg w)
      (fun D => D.gate' (r + k + (D.cut (w + 1) + 1 + 3200) + g * ((z - 1) / 1088 + max 1 ((D.cut (w + 1) + 1086) / 1088))) + 1) (ask' · .all)) :
    Nz L a g (.comp c (.comp c' .fst)) (node X Y) w 0 (fun n => m + 4 + paid n (r + k + min n (w + 1) + 3201)) (sponge z w) (fun _ => 0) ∧
      Sh' L a g (.comp c (.comp c' .fst)) (node X Y) (reg w) := by
  have all := lz_comp (h' := lz_comp (h' := lz_fst (A := node X Y)) (h := .of H)) (h := call)
  refine ⟨⟨_, _, all.into (reg_in le_rfl), fun d n l => ⟨?_, ask_under ⟨le_rfl, Need.le_all' _, trivial⟩⟩⟩, all.sh⟩
  beta_reduce
  have := gate_lev l (r + k + (d.cut (w + 1) + 1 + 3200) + g * ((z - 1) / 1088 + max 1 ((d.cut (w + 1) + 1086) / 1088)))
  have := cut_lev d w; have := cut_most' d (w + 1)
  have := Nat.mul_le_mul_left g (show (z - 1) / 1088 + max 1 ((d.cut (w + 1) + 1086) / 1088) ≤
    (z - 1) / 1088 + max 1 ((min n (w + 1) + 1086) / 1088) by omega)
  unfold sponge paid; split_ifs at * <;> omega
def Owns (b r : ℕ) (N : Ab') : Prop := ∀ n, N.Has n → n = .bits 1 ∧ b = 0 ∧ r = 2 ∨ ∃ i ∈ Finset.Ico b r, n = .known (num i)
theorem owns_num (h : b ≤ i) (h' : i < b') : Owns b b' (kn (num i)) := fun _ e => .inr ⟨i, Finset.mem_Ico.2 ⟨h, h'⟩, e⟩
theorem live_node [l : Live' Y] {t : Shape} (p : (node X Y).Has t) : t = .node t.left t.right := by
  rcases t with (_ | _) | _ | _ | _
  exacts [p.1.elim, (nomatch l.out _ p.2.2), rfl, p.1.elim, p.1.elim]
theorem nz_lane (o : Owns b b' N) (H : Gt' (lanes low a b b' τ) a g c X (node N (node K (kn (num w)))) m) [Live' K]
    [Wire' (node N (node K (kn (num w)))) r] [Txt' (node N (node K (kn (num w)))) k] [Siz (node N (node K (kn (num w)))) z]
    (hw : w < 2 ^ 32) (hw' : 1 ≤ w) : Nz (lanes low a b b' τ) a g (.comp (.keep 18) (.comp c .fst)) (node X Y) w 0
      (fun n => m + 4 + paid n (r + k + min n (w + 1) + 3201)) (sponge z w) (fun _ => 0) ∧
      Sh' (lanes low a b b' τ) a g (.comp (.keep 18) (.comp c .fst)) (node X Y) (reg w) :=
  nz_paid H (lz_paid (o := some 18) (fun _ => rfl) (reg_bits hw' le_rfl) fun t p => by
    have e : t.right.right = .known (num w) := p.2.2.2.2
    refine ⟨?_, fun d D le => ⟨Nat.add_le_add_right (word_facts le).1 3200, (word_facts le).2⟩⟩
    rw [live_node p]
    refine (if_pos (o _ p.2.1)).trans ((lends_out (.inl rfl)).trans ?_)
    rw [out_one (by rw [e]; exact Nat.size_le.2 hw), e]; rfl)
theorem nz_below (hi : i < min b b') (H : Gt' (lanes true a b b' τ) a g c X (node (kn (num i)) K) m) [Live' K]
    [Wire' (node (kn (num i)) K) r] [Txt' (node (kn (num i)) K) k] [Siz (node (kn (num i)) K) z] :
    Nz (lanes true a b b' τ) a g (.comp (.keep 16) (.comp c .fst)) (node X Y) 2049 0
      (fun n => m + 4 + paid n (r + k + min n (2049 + 1) + 3201)) (sponge z 2049) (fun _ => 0) ∧
      Sh' (lanes true a b b' τ) a g (.comp (.keep 16) (.comp c .fst)) (node X Y) (reg 2049) :=
  nz_paid H (lz_paid (o := some 16) (fun _ => rfl) (reg_bits (by decide) le_rfl) fun t p => by
    refine ⟨?_, fun d D le => ⟨Nat.add_le_add_right (word_facts le).1 3200, (word_facts le).2⟩⟩
    rw [live_node p, show t.left = .known (num i) from p.2.1]
    exact if_pos ⟨rfl, hi⟩)
theorem lz_digest (o : Owns b b' N) (hw : 1088 ≤ w) [Live' K] [Wire' (node N K) r] [Txt' (node N K) k] [Siz (node N K) z] :
    Lz' (lanes low a b b' (.table T (.bits w))) a g (.keep 17) (node N K) (Ab'.span w w)
       (fun D => D.gate' (r + k + ((640 + (D.cut (w + 1) + 1) + 2 * a) * a + 3200) + g * ((z - 1) / 1088 + max 1 1)) + 1) (ask' · .all) :=
  lz_paid (o := some 17) (Q := fun _ => 1) (fun _ => rfl) (span_bits (by omega) le_rfl le_rfl) fun t p => by
    refine ⟨?_, fun d D le => ⟨Nat.add_le_add_right (Nat.mul_le_mul_right a (by have := (word_facts (w := w) le).1; omega)) 3200, le_rfl⟩⟩
    rw [live_node p]
    exact if_pos ⟨o _ p.2.1, by rwa [width_word]⟩
theorem digest_le {D : Need} {n : ℕ} (h : D.gate' 1 ≤ n) (h' : D.cut (w + 1) ≤ n) :
    D.gate' (r + k + ((640 + (D.cut (w + 1) + 1) + 2 * a) * a + 3200) + g * ((z - 1) / 1088 + max 1 1)) ≤
      paid n (r + k + 3200) + g * paid n ((z - 1) / 1088 + 1) + paid n (641 + min n (w + 1) + 2 * a) * a := by
  have := cut_most' D (w + 1)
  have := Nat.mul_le_mul_right a (show 640 + (D.cut (w + 1) + 1) + 2 * a ≤ 641 + min n (w + 1) + 2 * a by omega)
  unfold paid; cases D <;> simp only [Need.gate', max_self] at * <;> split_ifs <;> omega
theorem tot_digest (o : Owns b b' N) (hw : 1088 ≤ w) (H : Gt' (lanes low a b b' (.table T (.bits w))) a g c A (node N K) m) [Live' K]
    [Wire' (node N K) r] [Txt' (node N K) k] [Siz (node N K) z] :
    Tot (lanes low a b b' (.table T (.bits w))) a g (.comp (.keep 17) c) A w 0 (fun n => m + 2 + paid n (r + k + 3200))
      (fun n => paid n ((z - 1) / 1088 + 1)) fun n => paid n (641 + min n (w + 1) + 2 * a) := by
  refine ⟨_, _, (lz_comp (h' := .of H) (h := lz_digest o hw)).into (span_in le_rfl), fun d n l => ?_⟩
  have := digest_le (r := r) (k := k) (a := a) (g := g) (z := z) (D := d) (n := n) (by have := gate_lev l 1; split_ifs at this <;> omega)
    ((cut_lev d w).trans l)
  beta_reduce; omega

variable {l : ℕ → ℕ} {t : List ℕ} {u : Shape} {e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ ℓ W : ℕ}
theorem tot_ends (H : Tot L a g c A w s f q p) (ht : A.Has u) (r : Row l j t [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄])
    (hj : j ≠ 1) (hW : (Forgery.answer j).width = W) (h : ∀ n P, n ≤ w + 1 → n ≤ 1088 * P + 1 ∨ W ≤ 1088 * P →
      f n + i ≤ e₀ + e₁ * k + e₂ * ℓ.size + e₁₂ * (P - 1) ∧
      q n ≤ (if 2 < j ∧ 9 < P then 2 else 1) * (e₅ + e₆ * ((k + e₇) / 1088)) + (if k ≤ e₈ then e₁₁ else 0) + e₁₄ * (P - 1) ∧
      p n ≤ e₃ + e₄ * a + (if k ≤ e₈ then e₉ + e₁₀ * a else 0) + e₁₃ * (P - 1)) :
    ∃ x ∈ lay L a g c u, ∀ d, x.pre + (x.back d).1 + i ≤ ends l a g j k ℓ (Forgery.perms j d) := by
  obtain ⟨x, k1, k2⟩ := H.ends ht W
  refine ⟨x, k1, fun d => ?_⟩
  obtain ⟨n, n1, n2, n3⟩ := k2 d
  have pe : Forgery.perms j d = (d.cut (W + 1) + 1086) / 1088 := by rw [Forgery.perms, if_neg hj, ← hW]; rfl
  rw [pe, r.ends]
  generalize (d.cut (W + 1) + 1086) / 1088 = P at *
  obtain ⟨b1, b2, b3⟩ := h n P n1 n2
  replace b2 := Nat.mul_le_mul_left g b2; replace b3 := Nat.mul_le_mul_right a b3
  generalize (if 2 < j ∧ 9 < P then 2 else 1) = I at *; generalize (k + e₇) / 1088 = Q at *; generalize P - 1 = m at *
  split_ifs at * <;> nlinarith
end
end MoulinMajority.Counted.Kept
