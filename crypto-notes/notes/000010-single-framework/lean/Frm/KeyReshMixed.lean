import Frm.KeyReshBadB
import Frm.KeyReshLive
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {Pt Pb L X O A C A' C' K α : Type} [CommRing K] [Mod K X] [Mod K O]
attribute [local irreducible] Dist.bind

section keeps
variable {Q Y Q₂ Y₂ σ β : Type}
/-- All calls of the program are in ok. -/
def Asks (ok : Q → Prop) : Prog Q Y α → Prop
  | .ret _ => True
  | .ask q k => ok q ∧ ∀ a, Asks ok (k a)
  | .coin _ k => ∀ b, Asks ok (k b)
theorem Asks.bind {ok : Q → Prop} {P : Prog Q Y α} {k : α → Prog Q Y β} (h : Asks ok P) (hk : ∀ a, Asks ok (k a)) : Asks ok (P.bind k) := by
  induction P with
  | ret x => exact hk x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Asks.map {ok : Q → Prop} {P : Prog Q Y α} (h : Asks ok P) (f : α → β) : Asks ok (P.map f) := h.bind fun _ => trivial
theorem Asks.inL {ok : Q ⊕ Q₂ → Prop} {P : Prog Q Y α} (h : Asks (fun q => ok (.inl q)) P) : Asks ok (inL P : Prog _ (Y ⊕ Y₂) α) := by
  induction P with
  | ret x => trivial
  | ask q k ih => simp only [Comp.inL]; exact ⟨h.1, fun a => by cases a with | inl y => exact ih y (h.2 y) | inr _ => exact fun b => b.elim⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem asks_any (P : Prog Q Y α) : Asks any P := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ⟨trivial, ih⟩
  | coin d k ih => exact ih
def Keeps (st : Step σ Q Y) (ok : Q → Prop) (I : σ → Prop) : Prop :=
  ∀ s q, I s → ok q → ∀ F : Y × σ → Rat, (∀ a t, I t → F (a, t) ≤ 0) → (st s q).E F ≤ 0
theorem Keeps.run {st : Step σ Q Y} {ok I} (h : Keeps st ok I) {P : Prog Q Y α} (hP : Asks ok P) :
    ∀ s, I s → ∀ F : α × σ → Rat, (∀ a t, I t → F (a, t) ≤ 0) → (P.run st s).E F ≤ 0 := by
  induction P with
  | ret x => intro s i F z; rw [E_ret]; exact z _ _ i
  | ask q k ih => intro s i F z; rw [E_ask]; exact h _ _ i hP.1 _ fun a t w => ih a (hP.2 a) t w F z
  | coin d k ih => intro s i F z; rw [E_coin]; exact E_le_const _ Rat.le_refl fun b _ => ih b (hP b) s i F z
theorem le_zero {d : Dist β} {F : β → Rat} (h : ∀ x, F x ≤ 0) : d.E F ≤ 0 := E_le_const _ Rat.le_refl fun x _ => h x
end keeps

variable (e : Code K X O) (D : Dist X) (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop) (S : Src Pt Pb X A C)
/-- A party requests below only in the form of its group. -/
def Own (nw : Pt → Bool) (i : Pt) (ρ : Req Pt (RL Pt L X O) X O) : Prop := ∀ r, ρ.lab = some r → ρ = tr (nw i) r
def OwnQ (nw : Pt → Bool) : RQ Pt Pb L X O → Prop | .inl (.opn i ρ) => Own nw i ρ | _ => True
structure Sorted (cor nw : Pt → Bool) (b : BSt Pt Pb (RL Pt L X O) X O) : Prop where
  log : ∀ x ∈ b.log, Own nw x.1 x.2.1
  al : ∀ x ∈ b.allowed, ∀ j ∈ x.2.W, cor j = false → b.Asked j x.2
theorem low_keeps : Keeps (loS (L := L) (O := O) K D p cor Q S) (OwnQ nw) fun s => Sorted cor nw s.1.1 := by
  rintro ⟨⟨b, x⟩, tg⟩ ((⟨i, g⟩ | ⟨i, ρ⟩ | ⟨i, ρ⟩) | q) h o F z
  · exact le2 ((E_map _ _ _).trans (box_info _ (loH D p S) b x i g _)) rfl (le_zero fun r => z _ _ ⟨h.log, h.al⟩)
  · refine le2 ((E_map _ _ _).trans (box_opn _ (loH D p S) b x i ρ _)) rfl ?_
    split
    · refine le_zero fun r => z _ _ ?_
      dsimp only; split
      · exact ⟨fun y m => (List.mem_cons.1 m).elim (fun w => w ▸ o) (h.log y),
          fun y m j a c => (h.al y m j a c).imp fun _ => List.mem_cons_of_mem _⟩
      · exact ⟨h.log, h.al⟩
    · exact z _ _ h
  · exact le2 ((E_map _ _ _).trans (box_get _ (loH D p S) b x i ρ _)) rfl (z _ _ h)
  · exact le2 (E_map _ _ _) rfl (le_zero fun r => z _ _ h)
theorem asks_pubOf (i : Pt) (g : Nat) : Asks (fun q => OwnQ (Pb := Pb) nw (.inl q)) (pubOf i g : LP Pt Pb L X O _) :=
  ⟨trivial, fun a => by dsimp only; split <;> trivial⟩
theorem asks_loadAll (i : Pt) : ∀ l, Asks (fun q => OwnQ (Pb := Pb) nw (.inl q)) (loadAll i l : LP Pt Pb L X O _)
  | [] => trivial
  | g :: l => (asks_pubOf nw i g).bind fun o => by split; exact asks_loadAll i l; trivial
theorem asks_tag (q) : Asks (OwnQ nw) (inR (call q) : Prog (RQ Pt Pb L X O) (BB Pb O ⊕ Bool) Bool) := by
  simp only [inR, call]; exact ⟨trivial, fun a => by cases a with | inl _ => exact fun b => b.elim | inr _ => trivial⟩
theorem hon_keeps : Keeps (Key.resh (L := L) e D p cor nw Q S).hon any fun s => Sorted cor nw s.2.1.1 := by
  rintro ⟨ps, x⟩ q h - F z
  refine le2 (E_wrap _ _ _ _ _ _) rfl ((low_keeps D p cor nw Q S).run (Asks.map (Asks.inL ?_) _) x h _ fun _ _ w => z _ _ w)
  cases q <;> simp only [above]
  · split; trivial; exact ⟨trivial, fun _ => trivial⟩
  · split
    · split; exact (asks_loadAll nw _ _).map _; exact ⟨fun r w => by cases w; rfl, fun _ => trivial⟩
    · trivial
  · exact Asks.map (P := call _) ⟨trivial, fun _ => trivial⟩ _
theorem adv_keeps : Keeps (Key.resh (L := L) e D p cor nw Q S).adv any fun s => Sorted cor nw s.2.1.1 := by
  rintro ⟨ps, ⟨b, x⟩, tg⟩ (⟨i, a⟩ | ((_ | ⟨i, ρ⟩) | q) | _) h - F z
  · refine le2 ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) rfl ((low_keeps D p cor nw Q S).run ?_ _ h _ fun _ _ w => z _ _ w)
    simp only [reshare]; split
    · trivial
    · refine Asks.map ?_ _
      obtain W | W | ⟨W, p, d⟩ := a <;> simp only [step] <;> split
      · trivial
      · exact (Asks.inL (P := call _) ⟨fun r w => (nomatch w), fun _ => trivial⟩).map _
      · trivial
      · refine (Asks.inL (P := call _) ⟨trivial, fun _ => trivial⟩).bind fun a => ?_
        split
        · refine (Asks.inL (asks_pubOf nw _ _)).bind fun o => ?_
          split
          · exact (asks_tag nw _).map _
          · trivial
        · trivial
      · refine (asks_tag nw _).bind fun b => ?_
        split
        · exact (Asks.inL (asks_pubOf nw _ _)).map _
        · trivial
      · trivial
  · exact le2 ((E_map2 _ _ _ _).trans ((E_map _ _ _).trans (box_log (linBox K cor Q) (loH D p S) b _ _))) rfl (z _ _ h)
  · refine le2 ((E_map2 _ _ _ _).trans ((E_map _ _ _).trans (box_allow (linBox K cor Q) (loH D p S) b _ i ρ _))) rfl ?_
    split
    · next c => exact z _ _ ⟨h.log, fun y m => (List.mem_cons.1 m).elim (fun w => by cases w; exact c.2) (h.al y)⟩
    · exact z _ _ h
  · exact le2 ((E_map2 _ _ _ _).trans (E_map _ _ _)) rfl (le_zero fun r => z _ _ h)
  · exact le2 (E_map2 _ _ _ _) rfl (le_zero fun r => z _ _ h)

/-- After T, the party i asks for the value of r. -/
def thenGet {A C : Type} (T : Prog (BH Pt L X O ⊕ A) (BB Pb O ⊕ C) α) (i : Pt) (r : Req Pt L X O) : Prog (BH Pt L X O ⊕ A) (BB Pb O ⊕ C) Bool :=
  T.bind fun _ => .ask (.inl (.get i r)) fun a => .ret (match a with | .inl (.val (some _)) => true | _ => false)
/-- A set with honest members of both groups gets no value of a map on the key, for a target that holds a copy of X. -/
theorem silent_code {δ : Rat} {R : Res (BH Pt (RL Pt L X O) X O) (BB Pb O) A' C'} {σ}
    (h : Realizes δ R σ ((box (linBox K cor Q)).on ((masked D p).on S))) {r : Req Pt L X O} (hG : 0 ∈ r.G) {a b : Pt}
    (ha : a ∈ r.W ∧ cor a = false ∧ nw a = false) (hb : b ∈ r.W ∧ cor b = false ∧ nw b = true) (T : Prog _ _ α) (i : Pt) :
    Ev.pr (withResh e cor nw Q R) (thenGet T i r) ≤ δ := by
  refine Rat.le_trans (((h.parL (tags cor)).under (reshare e cor nw Q)) _ (thenGet T i r) _ Ev.test_id) ?_
  refine (fun x (k : x ≤ 0) => by grind : ∀ x : Rat, x ≤ 0 → x + δ ≤ δ) _ ?_
  have keep : Keeps (((σ.left _ _).right _ _).on (Key.resh (L := L) e D p cor nw Q S)).sys.step any fun s => Sorted cor nw s.2.2.1.1 := by
    rintro ⟨t, s⟩ (q | q) w - F z
    · exact le2 (E_map2 _ _ _ _) rfl (hon_keeps e D p cor nw Q S s q w trivial _ fun _ _ y => z _ _ y)
    · exact le2 ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) rfl
        ((adv_keeps e D p cor nw Q S).run (asks_any _) s w _ fun _ _ y => z _ _ y)
  rw [E_out]
  refine le2 ((E_map2 _ _ _ _).trans ((E_bind _ _ _).trans ((E_map2 _ _ _ _).trans (E_congr _ fun _ =>
    (E_map _ _ _).trans (E_pure _ _))))) rfl (le_zero fun s => ?_)
  refine le2 (E_run_bind _ _ _ _ _) rfl (keep.run (asks_any T) _ ⟨fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil⟩ _ ?_)
  rintro _ ⟨t, ps, ⟨bl, x⟩, tg⟩ w
  refine le2 ((E_ask _ _ _ _ _).trans ((E_map2 _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans
    ((lo_inL D p cor Q S _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (box_get _ _ bl _ i _ _)))))))) rfl ?_
  rw [if_neg fun m => ?_]
  · exact le2 (E_ret _ _ _ _) rfl Rat.le_refl
  · obtain ⟨_, u⟩ := w.al _ m a ha.1 ha.2.1
    obtain ⟨_, v⟩ := w.al _ m b hb.1 hb.2.1
    have z : (tr (nw a) r).G = (tr (nw b) r).G := congrArg Req.G ((w.log _ u r rfl).symm.trans (w.log _ v r rfl))
    rw [ha.2.2, hb.2.2] at z
    exact nomatch List.map_inj_left.1 z 0 hG
end Frm.Key
