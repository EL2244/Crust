import Sylvanite.Proof.Math.Passwords.YardOff.Defs
import Sylvanite.Proof.Math.Passwords.YardOff.SlipKit
/-! In the ideal world a record opens to another data key only after a collision or a preimage of zero. -/
open ENNReal
namespace Sylvanite.Pw.Web
open Final Final.Model Final.Uc Harden
open Sylvanite.Comp hiding pure
variable {Leak α β γ : Type} {M : Model Bytes H}

theorem sp_of_bis {Q} {R : Q → Type} {fit : ∀ q, R q → Prop} {Φ : β → γ → Prop} {P : γ → Prop} {c : Comp Q R β} {c'}
    (h : Bis Φ c c') (s : SP (fun _ => 0) fit P c' 0) : SP (fun _ => 0) fit (fun a => ∃ b, Φ a b ∧ P b) c 0 := by
  induction h with
  | pure y => exact ⟨_, y, s⟩
  | query q _ ih => exact ⟨le_rfl, fun r e => ih r (s.2 r e)⟩
  | sample p _ ih => exact fun r e => ih r (s r e)

theorem bis_sim {Q Q' σ} {R : Q → Type} {R' : Q' → Type} {Φ : β → γ → Prop} {c : Comp Q R β} {c'} (h : Bis Φ c c')
    (k : ∀ q, σ → Comp Q' R' (R q × σ)) (l) :
    Bis (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) (c.sim k l) (c'.sim k l) := by
  induction h generalizing l with
  | pure y => exact .pure ⟨y, rfl⟩
  | query q _ ih => exact (Bis.refl _).bind fun a _ e => e ▸ ih _ _
  | sample p _ ih => exact .sample p fun r => ih r _

theorem scost_unmap {Q} {R : Q → Type} {w : Q → ℕ} {g : β → γ} {c : Comp Q R β} {n}
    (h : SCost w (g <$> c) n) : SCost w c n := by
  induction c generalizing n with
  | pure a => trivial
  | query q k ih => exact ⟨h.1, fun r e => ih r (h.2 r e)⟩
  | sample p k ih => exact fun b e => ih b (h b e)

variable (hard : Stretch → Bytes → Bytes → Bytes) (S : Scheme Bytes H Leak) (ver : Bool)
  (Y : Simulator M (World.rom Bytes H encD) Leak)

abbrev Kept := HS Y × List (Bytes × Block)

/-- The ideal calls, with a list of the parties' hashes. -/
noncomputable def listing (q : Call ℕ ℕ ℕ) (s : Kept Y) : (World.rom Bytes H encD).M.Prog (q.Ans × Kept Y) :=
  (fun o => (o.1, o.2, mark q o.1 s.2)) <$> hcall hard S Y ver q s.1

noncomputable def listStep {G RG} (g : Game G RG α) : ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit), g.σ ℕ ℕ ℕ × Kept Y →
    (World.rom Bytes H encD).M.Prog (SumR (SumR M.RE H) (SumR RG fun _ => List Leak) q × (g.σ ℕ ℕ ℕ × Kept Y))
  | .inl q, s => (fun o => (o.1, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, (s.2.1.1, o.2), s.2.2)) <$>
      Uc.sim Y (.inl q) s.2.1.2
  | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim (listing hard S ver Y) s.2
  | .inr (.inr _), s => pure (s.2.1.1, s)

theorem list_drop {G RG} (g : Game G RG α) (A : Adv M Leak G RG α) (s) :
    (fun o => (o.1, o.2.1, o.2.2.1)) <$> A.sim (listStep hard S ver Y g) s =
      A.sim (hybStep hard S Y ver g) (s.1, s.2.1) := by
  refine Eq.trans ?_ (id_map _)
  refine Bis.eq (Bis.map (Bis.sim (fun (a : g.σ ℕ ℕ ℕ × Kept Y) (b : g.σ ℕ ℕ ℕ × HS Y) => b = (a.1, a.2.1)) ?_ A rfl) ?_)
  · rintro (q | q | q) s _ rfl
    · exact Bis.both _ fun _ => ⟨rfl, rfl⟩
    · refine (Bis.sim (fun (a : Kept Y) (b : HS Y) => b = a.1) ?_ _ rfl).map ?_
      · rintro q s _ rfl
        simpa [listing] using Bis.both (Ψ := fun (o : q.Ans × Kept Y) o' => o.1 = o'.1 ∧ o'.2 = o.2.1)
          (hcall hard S Y ver q s.1) (f' := id) (f := fun o => (o.1, o.2, mark q o.1 s.2)) fun _ => ⟨rfl, rfl⟩
      · rintro a b ⟨e, e'⟩; exact ⟨congrArg Prod.fst e, Prod.ext (congrArg Prod.snd e.symm) e'⟩
    · exact .pure ⟨rfl, rfl⟩
  · rintro a b ⟨e, e'⟩; exact Prod.ext e e'.symm

def deal (f : Bytes → Block) : Contract ℕ ℕ (Kept Y) where
  f s := f (domain ++ s)
  hard := hard
  seen w s := (domain ++ s, f (domain ++ s)) ∈ w.2
  key _ _ _ := True
  st _ _ _ _ _ := True
  out _ _ _ _ := True

section
variable (F : ∀ q : Bytes ⊕ Point, SumR H (fun _ => Digest) q)

abbrev True' (w : Kept Y) : Prop := ∀ e ∈ w.2, e.2 = F (.inl e.1)
abbrev dealt := deal hard Y fun s => F (.inl s)

theorem listing_gives (q w) (hw : True' Y F w) : SP (fun _ => 0) (fixedBy F)
    (fun o => (dealt hard Y F).Le w o.2 ∧ (dealt hard Y F).Gives (SK := ℕ) q w o.1 o.2 ∧ True' Y F o.2) (listing hard S ver Y q w) 0 := by
  have R : ∀ l, (dealt hard Y F).Le w (l, w.2) := fun _ => ⟨fun _ => id, fun _ _ => id, fun _ _ _ _ => id⟩
  rcases q with b | n | _ | q
  · exact ⟨le_rfl, fun _ e => ⟨⟨fun _ m => .tail _ m, fun _ _ => id, fun _ _ _ _ => id⟩,
      ⟨e, by subst e; exact .head _⟩, List.forall_mem_cons.2 ⟨e, hw⟩⟩⟩
  · exact SP.map (SP.map (SP.coin _) (T := fun o : Bytes × HS Y => o.1.length = n) (n := 0) fun _ e => length_bytes e)
      fun _ e => ⟨R _, e, hw⟩
  · exact ⟨R _, rfl, hw⟩
  · exact SP.map (.of_cost (Cost.zero _)) fun _ _ => ⟨R _, by cases q <;> simp [Contract.Gives, deal], hw⟩

theorem duo_inv (shape) (p : Duo Rogue Rogue.Ans ℕ ℕ ℕ β) {t w} (h : (dealt hard Y F).Inv t w) (hw : True' Y F w) :
    SP (fun _ => 0) (fixedBy F) (fun o => (dealt hard Y F).Inv o.1.2 o.2 ∧ True' Y F o.2)
      ((p.sim (Duo.onto (Shop.step shape)) t).sim (listing hard S ver Y) w) 0 := by
  induction p generalizing t w with
  | pure a => exact ⟨h, hw⟩
  | sample p k ih => exact fun b _ => ih b h hw
  | query q k ih =>
    rw [sim_query, sim_bind]
    rcases q with q | q
    · exact (Contract.WP.sound (True' Y F) (fun q w _ => listing_gives hard S ver Y F q w) (Contract.step_wp shape q h) hw).bind
        fun _ e => ih _ e.1 e.2
    · simp only [Duo.onto, sim_map, sim_ask]
      exact SP.bind (m := 0) (SP.map (listing_gives hard S ver Y F q w hw)
        (T := fun o => (dealt hard Y F).Inv o.1.2 o.2 ∧ True' Y F o.2) fun _ e => ⟨h.le e.1, e.2.2⟩) fun _ e => ih _ e.1 e.2
end

variable [Raid.Channel] (shape : Bytes → Option Shape) (rates : Rate × Rate)

noncomputable def hallOff_costed (win : ∀ {K St SK}, α → Hall K St SK → Prop) (a : Price) (U) :
    (hallOff shape rates win).Costed a 0 (fun
      | .call q => q.cost a | .look _ => 0 | .keep c x _ => (Raid.Op.enrol c x [] []).cost a) (fun _ => 0) U where
  I _ s := s.site.Small
  init := ⟨nofun, nofun⟩
  step := by
    rintro (q | x | ⟨c, x, y⟩) _ s h
    · exact (Raid.Site.step_cost shape rates h false q).map (fun _ e => e) le_rfl
    · exact h
    · exact (Raid.Site.step_cost shape rates h false _).map (fun _ e => by dsimp only; split <;> exact e) le_rfl
  tick _ _ _ h := h

theorem slip_cost {a c} (st : Steps Y a c) {B : Adv M Leak Loud Loud.Ans α} {b} (hb : Loud.weights.Bounds B b) (win) :
    SCost (Sum.elim (Model.cost _) fun _ => 1) (hybProg hard S Y ver (hallOff shape rates win) B)
      (0 + (a * b.hash + (16 * c + 128) * b.calls)) :=
  let p : Price := { block := 1, gen := c, corrupt := c, eval := 2 * c, load := c, start := c, fin := c + 1 }
  hybProg_cost hard S ver (wh := 1) (wp := 1) (x := fun q => a * Sum.elim M.cost (fun _ => 1) q) (c := fun _ => c)
    ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ e => Empty.elim e, st.flat⟩ (a := p)
    ⟨le_rfl, le_rfl, fun _ => le_rfl, fun _ _ _ => (two_mul c).ge, fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩
    (hallOff_costed shape rates win p 0)
    (((Cost.smul a hb.hash).add (Cost.smul _ hb.calls)).mono_weight (by
      rintro (_ | (q | _ | _) | _) <;> simp [Loud.weights, Raid.Op.cost, p]
      · cases q <;> simp <;> omega
      · omega)) ((Cost.zero B).mono_weight (by rintro (_ | _ | _) <;> exact le_rfl))

theorem slip_inv (F : ∀ q : Bytes ⊕ Point, SumR H (fun _ => Digest) q) (B : Adv M Leak Loud Loud.Ans α) :
    SP (fun _ => 0) (fixedBy F) (fun o => True' Y F o.2.2 ∧ (o.2.1.slipped → Unlucky o.2.2.2))
      (B.sim (listStep hard S ver Y (hallOff shape rates fun (_ : α) s => s.slipped)) ({}, ([], Y.init, {}), [])) 0 := by
  refine (SP.sim (w := fun _ => 0) (fit := fun _ _ => True) (fun s : Hall ℕ ℕ ℕ × Kept Y => True' Y F s.2 ∧
    ∃ w t, Under s.1.site w t ∧ (s.1.slipped → Clash t) ∧ (dealt hard Y F).Inv t s.2) ?_ (.of_cost (Cost.zero B))
    ⟨fun _ h => absurd h List.not_mem_nil, {}, {}, ⟨rfl, rfl, rfl, rfl, .nil, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩,
      fun h => absurd h Bool.false_ne_true, Contract.inv_init⟩).mono ?_ le_rfl
  · rintro (q | q | q) ⟨s, k⟩ ⟨x, w, t, u, y, z⟩
    · exact SP.map (.of_cost (Cost.zero _)) fun _ _ => ⟨trivial, x, { w with site := core _ }, t,
        { u with site := rfl }, y, z.le ⟨fun _ => id, fun _ _ => id, fun _ _ _ _ => id⟩⟩
    · exact SP.map (sp_of_bis (bis_sim (masked_step shape rates q u y) _ k) (duo_inv hard S ver Y F shape _ z x))
        fun _ ⟨_, ⟨⟨_, i, j⟩, e⟩, l, m⟩ => ⟨trivial, e ▸ m, _, _, i, j, e ▸ l⟩
    · exact ⟨trivial, x, w, t, u, y, z⟩
  · rintro o ⟨-, x, w, t, -, y, z⟩
    refine ⟨x, fun j => ?_⟩
    obtain ⟨l, hl, l', hl', y, y'⟩ := y j
    rcases z.binding (sh := shape) (SK := ℕ) (List.any_eq_true.2 ⟨l, hl,
      decide_eq_true (.inr ⟨l', hl', y, fun e => y' (e ▸ rfl)⟩)⟩) with ⟨a, a', m, m', d, c⟩ | ⟨a, m, c⟩
    exacts [.inl ⟨(_, _), _, _, m, m', by simpa using d, c⟩, .inr ⟨_, _, m, c⟩]

omit [Raid.Channel] in
theorem slip_num (a c b) : (((0 + (a * b.hash + (16 * c + 128) * b.calls) : ℕ) : ℝ≥0∞) + 2) ^ 2 * (1 / 2 ^ num(digestBits)) +
    ((0 + (a * b.hash + (16 * c + 128) * b.calls) : ℕ) + 1) * (1 / 2 ^ num(digestBits)) ≤ romErr 0 (Raid.raidWork a c b) := by
  have h : 0 + (a * b.hash + (16 * c + 128) * b.calls) + 2 ≤ Raid.raidWork a c b := by unfold Raid.raidWork; nlinarith
  generalize 0 + (a * b.hash + (16 * c + 128) * b.calls) = T at h
  generalize Raid.raidWork a c b = T' at h
  have h : (T : ℝ≥0∞) + 2 ≤ T' := by exact_mod_cast h
  simp only [romErr, Nat.cast_zero, zero_add, one_mul, mul_one_div]
  gcongr
  all_goals first | exact le_trans (add_le_add le_rfl one_le_two) h | norm_num

omit [Raid.Channel] in
theorem first48_any (i : Fintype Block) (j : Nonempty Block) (k) :
    Pr (@PMF.uniformOfFintype _ i j) (first num(digestBytes) · = k) ≤ 1 / 2 ^ num(digestBits) := by
  have e (α : Type) (i i' : Fintype α) (j : Nonempty α) : @PMF.uniformOfFintype _ i j = @PMF.uniformOfFintype _ i' j := by
    cases Subsingleton.elim i i'; rfl
  exact (congrArg (Pr · _) (e _ _ _ _)).trans_le (pr_first48 k)

theorem slip_ideal : SlipGoal shape rates hard S ver (M := M) := by
  intro Y a c _ _ st α B b hb
  have cost := slip_cost hard S ver Y shape rates st hb fun (_ : α) s => s.slipped
  have e : hybProg hard S Y ver (hallOff shape rates fun (_ : α) s => s.slipped) B = _ :=
    (list_drop hard S ver Y (hallOff shape rates fun (_ : α) s => s.slipped) B (({} : Hall ℕ ℕ ℕ), ([], Y.init, {}), [])).symm
  rw [e] at cost
  rw [hybrid, e, Functor.map_map, run_map', ← pr_true_eq, Privacy.Pr_map]
  refine le_trans ?_ (slip_num a c b)
  exact @unlucky_le _ _ (SumR H fun _ => Digest) _ _ _ Sum.inl Sum.inl_injective (fun _ r => r) (fun _ k => first48_any _ _ k) _ _
    (scost_unmap cost) (·.2.2.2) _ fun F => (slip_inv hard S ver Y shape rates F B).mono
      (fun _ x => ⟨x.1, fun j => x.2 (@of_decide_eq_true _ (Classical.propDecidable _) j)⟩) le_rfl

end Sylvanite.Pw.Web
