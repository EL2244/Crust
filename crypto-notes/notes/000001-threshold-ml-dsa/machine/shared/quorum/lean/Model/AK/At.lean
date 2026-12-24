import Model.AK.Open
import Model.PE.Hist
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {ro : RT K} {o : OSt K} {α : Type} {nk cm : Nat}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {Φ : Big → RT K → Rat} {f : NSt K → Big → NP K α} {X : KN K → KCall K → Prop}

theorem not_secret {n c} (hn : Nm s n) (ht : ¬ treeCall c) : ¬ Secret s (.row n c) := fun h => h.elim (fun y => ht y.1) fun ⟨m, y, _⟩ => ncls_base hn.2 m y
theorem row_sim (H : Core s t u κ ro o) {n c} (hn : Nm s n) (hc : ncls n = cls c) (ht : ¬ treeCall c) (q : ¬ (runCall c ∨ seedCall c))
    (g : look s.cn (n, c) = none) (hX : X n c) (N : Next X nk cm F κ s t u ro o (.key (tv s t κ n) c) Φ f) :
    L ro (.key (tv s t κ n) c) Φ ≤ V nk cm F (sask (.show (.row n c)) (f s)) t u o := by
  have a := H.sec n c hn hc
  simp only [whole, g, if_neg q] at a
  cases r : t (.row n c) with
  | some x => exact show_old H r (not_secret hn ht) (a.trans r) N
  | none =>
    rw [L_none (a.trans r), V_show_none r]
    exact E_mono _ fun x => N _ _ _ _ _ _ (H.newRow hn hc (fun _ => keep r) (fun j y _ => setAt_ne _ _ y)
      (by simp only [whole, g, if_neg q, setAt_self]) fun y => absurd y q)
      ⟨rfl, fun _ h => h, fun _ => keep r, fun j => (set_or j).imp id fun z => .inr ⟨n, c, hn, .inr hX, .inl z⟩, fun _ h _ => h, fun _ _ => D.look_keep (a.trans r), rfl⟩
      (by rw [D.look_cons, if_pos rfl])
/-- The handle holds bytes, or a name of the class of c under which c is read whole. -/
def Fits (s : NSt K) (h : Nat) (c : KCall K) : Prop := (∃ v, s.name h = .val v) ∨
  (Nm s (s.name h) ∧ ncls (s.name h) = cls c ∧ ¬ treeCall c ∧ ¬ (runCall c ∨ seedCall c) ∧ look s.cn (s.name h, c) = none)
/-- **eval, check, seal, tags.** -/
theorem at_sim (H : Core s t u κ ro o) (h1 : ∀ x r, Φ x r ≤ 1) {halt : NP K α} (hs : ∀ t u o, 1 ≤ V nk cm F halt t u o) {h c} (hf : Fits s h c)
    (hX : X (s.name h) c)
    (N : Next X nk cm F κ s t u ro o (.key (tv s t κ (s.name h)) c) Φ f) : L ro (.key (tv s t κ (s.name h)) c) Φ ≤ V nk cm F (atN halt s h c f) t u o := by
  unfold atN
  rcases hf with ⟨v, e⟩ | ⟨a, b, d, e, g⟩
  · rw [e] at N ⊢; exact call_sim H h1 hs N
  · split
    · rename_i v z; exact absurd (by rw [z]; rfl) a.2
    · exact row_sim H a b d e g hX N
theorem head_isB (x : Big) : IsB 64 (x.take 64) := by
  rw [← bytesOf_y]; exact ⟨bytesOf_length _, fun b hb => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb; exact (x.y i).isLt⟩
/-- **derive of a run key or seed under a name.** -/
theorem head_sim (H : Core s t u κ ro o) {n c} (hn : Nm s n) (hc : ncls n = cls c) (q : runCall c ∨ seedCall c) (g : look s.cn (n, c) = none)
    (hX : X n c) {f : NSt K → Bytes → NP K α} (N : Next X nk cm F κ s t u ro o (.key (tv s t κ n) c) Φ fun s x => f s (x.take 64)) :
    L ro (.key (tv s t κ n) c) Φ ≤ V nk cm F (headN n c (f s)) t u o := by
  have a := H.sec n c hn hc
  have b := (H.both n c).2 hn q
  have nr := not_secret hn (c := c) fun y => by cases c <;> first | exact y | exact q.elim id id
  simp only [whole, g, if_pos q] at a
  unfold headN
  cases r : t (.row n c) with
  | some x =>
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (show t (.junk n c) ≠ none from fun y => by rw [b.2 y] at r; cases r)
    rw [r, hz] at a
    rw [L_some a, V_show_some r, V_draw_some (by rw [hz]; nofun)]
    have := N _ _ _ _ _ _ (H.shown nr) ⟨rfl, fun _ h => h, fun _ _ => rfl, fun _ => .inl rfl, fun _ => filt nr, fun _ _ h => h, rfl⟩ a
    simpa only [set64_take z (head_isB x)] using this
  | none =>
    rw [r] at a
    rw [L_none a, V_show_none r, twist]
    refine E_mono _ fun x => ?_
    have j0 : setAt t (.row n c) (some x) (.junk n c) = none := by simp [setAt, b.1 r]
    rw [V_draw_none j0]
    refine E_mono _ fun z => ?_
    have k1 : ∀ j, t j ≠ none → setAt (setAt t (.row n c) (some x)) (.junk n c) (some z) j = t j := fun j y => by
      rw [keep j0 (set_ne y), keep r y]
    have k2 : setAt (setAt t (.row n c) (some x)) (.junk n c) (some z) (.row n c) = some x := by simp [setAt]
    have := N _ _ (.junk n c :: u) _ _ (set64 z (x.take 64)) ((H.newRow hn hc k1 (fun j y w => by rw [setAt_ne _ _ w, setAt_ne _ _ y])
      (by simp only [whole, g, if_pos q, k2, setAt_self]; rfl) fun _ => ⟨by rw [k2]; nofun, by rw [setAt_self]; nofun⟩).more
        fun _ y _ => List.mem_cons_of_mem _ y)
      ⟨rfl, fun _ h => h, k1, fun j => (set_or2 j).imp id fun z => .inr ⟨n, c, hn, .inr hX, z.imp id (⟨·, q⟩)⟩, fun _ h _ => List.mem_cons_of_mem _ h, fun _ _ => D.look_keep a, rfl⟩
      (by rw [D.look_cons, if_pos rfl])
    simpa only [set64_take z (head_isB x)] using this
/-- An answer is its coins and an independent rest. -/
theorem coins_twist (G : Big → Rat) : (unifT Big).E G = (unifT Ky).E fun m => (unifT Big).E fun z => G (setCoins z m) := by
  have a := PE.unifT_prod (α := Ky) (β := Big) fun x => G x.2
  have b := PE.unifT_prod (α := Ky) (β := Big) fun x => G (setCoins x.2 x.1)
  have c := PF.unifT_inj (α := Ky × Big) (fun x => (coinsOf x.2, setCoins x.2 x.1)) (fun x y e => by
    have e1 := congrArg Prod.fst e; have e2 := congrArg (·.2.1) e; have e3 := congrArg (·.2.2) e
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) e3)
    · simpa [setCoins] using congrFun e2 ⟨i.val, by omega⟩
    · by_cases h : i.val < 32
      · exact congrFun e1 ⟨i.val, h⟩
      · simpa [setCoins, h] using congrFun e2 i) fun x => G x.2
  simp only [PF.E_one PF.unifT_mass] at a
  exact a.symm.trans (c.symm.trans b)
theorem coins_set (z : Big) (m : Ky) : coinsOf (setCoins z m) = m := funext fun i => by simp [coinsOf, setCoins]

end E2E.AK
