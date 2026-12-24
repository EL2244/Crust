import OutsideTables.Proof.Honest.Prefer
import OutsideTables.Proof.Honest.Lists

/-! # The five actions on the ideal steps -/
noncomputable section
namespace OutsideTables.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp Plus Split statistic)
variable {p : Profile} (H : Bytes → Out) (key : Key) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q₀ : ℕ) {α : Type}

/-- The vault beside a fixed hash. -/
def beside : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => Vault.answer key x V
theorem fixed_serve (c : Code p α) (V : Vault p) : fixed H (c.serve (keeper key) V) = lawWith (beside H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b V)
  | ask x k ih => cases x with
    | inl x => exact (ih (H x) V).trans (PMF.pure_bind (H x, V) fun r => lawWith (beside H key) (k r.1) r.2).symm
    | inr x => exact congrArg (Vault.answer key x V).bind (funext fun r => ih r.1 r.2)
theorem keeper_beside : Keeper (p := p) H key (beside H key) := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl,
  fun _ _ _ _ r hr => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl, fun _ _ _ _ r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]⟩
def parties : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> OutsideTables.hash x
  | .inr x, B => Book.step C Cs Q₀ (B.Lets x) x B
/-- Signers and vault as one host. -/
def host := under (beside (p := p) H key) (parties C Cs Q₀)
variable {H key C Cs Q₀}
theorem mem_run {A : Adversary p α} {r} : r ∈ (fixed H ((around C Cs Q₀ A).serve (keeper key) {})).support ↔
    (r.1.1, r.1.2, r.2) ∈ (lawWith (host H key C Cs Q₀) A ({}, {})).support := by
  rw [fixed_serve, show around C Cs Q₀ A = A.serve (parties C Cs Q₀) {} by unfold around; congr 1, lawWith_serve, PMF.mem_support_map_iff]
  exact ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun h => ⟨_, h, rfl⟩⟩
theorem mem_host {x : Call p} {B : Book p} {V : Vault p} {k : Public} (h : B.key = some k) {z} : z ∈ (host H key C Cs Q₀ (.inr x) (B, V)).support ↔
    ((z.1, z.2.1), z.2.2) ∈ (lawWith (beside H key) (B.act C Cs Q₀ (B.Lets x) k x) V).support := by
  rw [host, under, PMF.mem_support_map_iff, parties, step_key h]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
theorem All.ask {x : Call p} {t : Book p × Vault p} {k : Public} {P : x.Reply → Book p × Vault p → Prop} (h : t.1.key = some k)
    (a : ∀ z ∈ (lawWith (beside H key) (t.1.act C Cs Q₀ (t.1.Lets x) k x) t.2).support, P z.1.1 (z.1.2, z.2)) : All (host H key C Cs Q₀) (ask x) t P :=
  All.call fun _ hz => a _ ((mem_host h).1 hz)
theorem All.act {x : Call p} {t : Book p × Vault p} {k : Public} {P : x.Reply → Book p × Vault p → Prop} (h : t.1.key = some k) {r B}
    (e : t.1.act C Cs Q₀ (t.1.Lets x) k x = Pure.pure (r, B)) (a : P r (B, t.2)) : All (host H key C Cs Q₀) (OutsideTables.ask x) t P :=
  All.ask h fun z hz => by rw [e] at hz; rw [mem_lawWith_pure.1 hz]; exact a

variable {I : MoulinTables.Vault p.helpers} {Y : Name → Vec 5 Fq} {l : Listing p} {e : Seeds p}
variable (key I l e) in
/-- The record of the list. -/
def Noted (picks : List Pick) (i : ℕ) (r : Record p) : Prop := r.list = l ∧ r.seeds = e ∧ r.named ∧
  (∀ k π, picks[k]? = some π → r.masks k = some (π, number key I l k π)) ∧ ∀ k, i ≤ k → r.verdicts k = none
variable (H key C Cs Q₀ I Y) in
def world : World p (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) (Book p × Vault p) Unit where
  host := host H key C Cs Q₀
  book := (·.1)
  shifts := (·.2.shifts)
  Inv s := s.2.items = I ∧ s.2.noise = Y
  Along l e held i s := ∃ r ∈ s.1.records l.coin, Noted key I l e (held.map (·.1)) i r

theorem list_all {s : Book p × Vault p} (rd : Ready key Cs l s.1) : All (host H key C Cs Q₀) ((idealHands Cs).list l) s fun e t => t.2 = s.2 ∧
    l.msg ∈ t.1.signed ∧ Phase key I Cs l e [] 0 s.1 t.1 ∧ ∃ r ∈ t.1.records l.coin, Noted key I l e [] 0 r := by
  refine (round_list (book := Prod.fst) (G := fun d (out : List (Option (Option (Seeds p)))) t => t.2 = s.2 ∧ (∀ j ∈ d, View.list l ∈ t.1.called j) ∧
      ((∀ j ∈ l.signers \ Cs, j ∈ d) → l.msg ∈ t.1.signed ∧ ∃ r ∈ t.1.records l.coin, Noted key I l ((out.getLastD none).join.getD 0) [] 0 r)) rd
    (fun d j rest out t sp g fr ok => All.ask (fr.key.trans rd.key) fun z hz => ?_)
    ⟨rfl, by simp, fun a => absurd (a _ rd.some.choose_spec) (by simp)⟩).bind fun out t ⟨g, fr, pre⟩ => ?_
  · have c : ∀ i ∈ d ++ [j], View.list l ∈ (listed l t.1 j).called i := fun i hi => by
      by_cases x : i = j
      · simp [x, listed, Book.calls]
      · simpa [listed, Book.calls, Book.put, Book.setMarks, x] using g.2.1 i (by simpa [x] using hi)
    rw [act_list ok] at hz
    split_ifs at hz with ag
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
      rw [law_vault] at hy
      exact ⟨⟨((keeper_beside H key).complete _ _ _ _ y hy).trans g.1, c, fun _ => ⟨by simp, _, update_self .., rfl, by simp, rfl, by simp, fun _ _ => rfl⟩⟩,
        rfl, List.subset_cons_self ..⟩
    · rw [mem_lawWith_pure.1 hz]
      exact ⟨⟨g.1, c, fun a => absurd (fun i hi => c i (a i hi)) ag⟩, .refl _⟩
  obtain ⟨sg, r, hr, n⟩ := g.2.2 fun j hj => mem_toList.2 hj
  generalize he : (out.getLastD none).join.getD 0 = e at n
  refine (round_seeds (book := Prod.fst) (key := key) (I := I) (e := e) (G := fun _ _ u => u.2 = s.2 ∧ u.1.signed = t.1.signed ∧ u.1.records = t.1.records)
    (fun d j rest o u sp k f li => ?_) ⟨g.1, rfl, rfl⟩ fr pre).bind fun _ u k => .pure ⟨k.1.1, k.1.2.1 ▸ sg, k.2, r, k.1.2.2 ▸ hr, n⟩
  have gate : u.1.Lets (.seeds j l.coin e) := ⟨r, k.2.2 ▸ hr, _, li, n.1, n.2.2.1, n.2.1.symm⟩
  exact All.act (f.key.trans rd.key) (act_seeds (key := key) (I := I) li gate) ⟨k, .refl _⟩

theorem ahead_all {s : Book p × Vault p} {B₀ : Book p} {picks : List Pick} {i : ℕ} {y : Plus} {π : Pick} (hI : s.2.items = I) (rd : Ready key Cs l B₀)
    (ph : Phase key I Cs l e picks i B₀ s.1) (al : ∃ r ∈ s.1.records l.coin, Noted key I l e picks i r) (hi : i ≤ picks.length)
    (lt : picks.length < l.positions.length) (hy : s.2.shifts (e, l, picks.length) = some y) (hπ : pickAt H key l picks.length y = some π) :
    All (host H key C Cs Q₀) ((idealHands Cs).ahead l picks.length π) s fun _ t => t.2 = s.2 ∧ Phase key I Cs l e (picks ++ [π]) i B₀ t.1 ∧
      ∃ r ∈ t.1.records l.coin, Noted key I l e (picks ++ [π]) i r := by
  refine (round_mask (book := Prod.fst) (π := π) (G := fun d (out : List (Option (Option Fp))) t => t.2 = s.2 ∧
      (∀ j ∈ d, View.mask l picks.length π ∈ t.1.called j) ∧ ∃ r ∈ t.1.records l.coin, Noted key I l e picks i r ∧ ((∀ j ∈ l.signers \ Cs, j ∈ d) →
        r.masks picks.length = some (π, number key I l picks.length π) ∧ (out.getLastD none).join.getD 0 = number key I l picks.length π)) rd.form.2.2 hi lt
    (fun d j rest out t sp g fr li => All.ask (fr.key.trans rd.key) fun z hz => ?_)
    ⟨rfl, by simp, al.imp fun r h => ⟨h.1, h.2, fun a => absurd (a _ rd.some.choose_spec) (by simp)⟩⟩ ph).bind fun out t ⟨g, pre⟩ => ?_
  · obtain ⟨g₁, g₂, r, hr, n, -⟩ := g
    have c : ∀ k ∈ d ++ [j], View.mask l picks.length π ∈ (withMask key I l e picks π picks.length i i t.1 j).called k := fun k hk => by
      by_cases x : k = j
      · simp [x, withMask, Book.calls]
      · simpa [withMask, Book.calls, Book.put, Book.setMarks, x] using g₂ k (by simpa [x] using hk)
    obtain ⟨a, ⟨b, x⟩ | ⟨r', hr', d', hd, b⟩⟩ := mask_mem (keeper_beside H key) li le_rfl lt (g₁ ▸ hy) hπ z hz <;> rw [b, a]
    · refine ⟨⟨g₁, c, r, hr, n, fun all => ?_⟩, .refl _⟩
      rcases x with x | x
      · rw [x] at hr; cases hr
      · exact absurd (fun k hk => c k (all k hk)) x
    · obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
      have hd' : d' = number key I l picks.length π := by
        simp only [beside, Vault.answer, pure, PMF.mem_support_pure_iff, Prod.mk.injEq, and_true] at hd
        rw [hd, number, ← hI, ← g₁]
      rw [hd']
      refine ⟨⟨g₁, c, _, update_self .., ⟨n.1, n.2.1, n.2.2.1, fun k π' hk => ?_, n.2.2.2.2⟩, fun _ => ⟨update_self .., by simp⟩⟩, .note ..⟩
      exact (update_of_ne (List.getElem?_eq_some_iff.1 hk).1.ne ..).trans (n.2.2.2.1 k π' hk)
  obtain ⟨g₁, -, r, hr, n, all⟩ := g
  obtain ⟨m, o⟩ := all fun j hj => mem_toList.2 hj
  rw [o]
  refine (round_open (book := Prod.fst) (key := key) (I := I) (e := e) (G := fun _ _ u => u.2 = s.2 ∧ u.1.records = t.1.records)
    (fun d j rest o u sp k f li => ?_) ⟨g₁, rfl⟩ pre).bind
    fun _ u k => .pure ⟨k.1.1, k.2, r, k.1.2 ▸ hr, n.1, n.2.1, n.2.2.1, fun k π' hk => ?_, n.2.2.2.2⟩
  · exact All.act (f.key.trans rd.key) (act_open li (by simp)) ⟨k, .refl _⟩
  by_cases x : k < picks.length
  · exact n.2.2.2.1 k π' (by rwa [List.getElem?_append_left x] at hk)
  · have := (List.getElem?_eq_some_iff.1 hk).1
    obtain rfl : k = picks.length := by simp at this; omega
    obtain rfl : π = π' := by simpa using hk
    exact m

theorem ask_all {t : Book p × Vault p} {r : Record p} {i : ℕ} {π : Pick} (hI : t.2.items = I) (hY : t.2.noise = Y) (k : t.1.key = some key.pub)
    (hr : t.1.records l.coin = some r) (a : r.list = l) (b : r.masks i = some (π, number key I l i π)) (c : r.verdicts i = none)
    (d : t.1.Agreed Cs l (.answer l i π (number key I l i π))) {z : Option (Vec 5 Fq)}
    (hz : z = if I.Passes key (l.at i) π.chal then some (Y (l.at i).attempt + modq (scale π.chal key.2.1)) else none) :
    All (host H key C Cs Q₀) (OutsideTables.ask (.ask l.coin i)) t fun x u =>
      x = some z ∧ u = (t.1.note l.coin { r with verdicts := update r.verdicts i (some z.isSome) }, t.2) := All.ask k fun y hy => by
  subst a
  simp only [Book.act, hr, Option.elim_some, b] at hy
  rw [if_pos ⟨c, d⟩] at hy
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hy
  rw [law_vault] at hx
  simp only [beside, Vault.answer, pure, PMF.mem_support_pure_iff, hI, hY] at hx
  have : x = (z, t.2) := by rw [hx, hz]; exact Prod.ext (if_congr Iff.rfl rfl rfl) rfl
  rw [this]; exact ⟨rfl, rfl⟩
theorem show_all {s : Book p × Vault p} {B₀ : Book p} {picks : List Pick} {i : ℕ} {r : Record p} (rd : Ready key Cs l B₀) (b : Bool)
    (pre : Inside key I Cs l e picks picks.length (i + 1) i (i + 1) picks.length B₀ s.1) (hr : s.1.records l.coin = some r) (a : r.list = l)
    (c : r.verdicts i = some b) : All (host H key C Cs Q₀) (everyone Cs l.signers fun j => OutsideTables.ask (.show j l.coin i b)) s fun _ t =>
      (t.2 = s.2 ∧ t.1.records l.coin = some r) ∧ if b then Ended Cs l i picks.length B₀ t.1 else Phase key I Cs l e picks (i + 1) B₀ t.1 := by
  have gate {u : Book p × Vault p} {j} (k : u.1.records l.coin = some r) (li : u.1.lists j l.coin = some (openAt key I l e picks picks.length (i + 1) i)) :
      u.1.Lets (.show j l.coin i b) := ⟨r, k, _, li, a, c⟩
  cases b
  · refine round_refuse (book := Prod.fst) (G := fun _ _ u => u.2 = s.2 ∧ u.1.records l.coin = some r) (fun d j rest o u sp k f li => ?_) ⟨rfl, hr⟩ pre
    exact All.act (f.key.trans rd.key) (act_show li (gate k.2 li) false) ⟨k, .refl _⟩
  · refine round_free (book := Prod.fst) (G := fun _ _ u => u.2 = s.2 ∧ u.1.records l.coin = some r) rd.form.2.2 (fun d j rest o u sp k f li => ?_) ⟨rfl, hr⟩ pre
    exact All.act (f.key.trans rd.key) (act_show li (gate k.2 li) true) ⟨k, .refl _⟩
theorem test_all {s : Book p × Vault p} {B₀ : Book p} {picks : List Pick} {i : ℕ} {π : Pick} (hI : s.2.items = I) (hY : s.2.noise = Y) (rd : Ready key Cs l B₀)
    (ph : Phase key I Cs l e picks i B₀ s.1) (al : ∃ r ∈ s.1.records l.coin, Noted key I l e picks i r) (le : picks.length ≤ l.positions.length)
    (hπ : picks[i]? = some π) : All (host H key C Cs Q₀) ((idealHands Cs).test l i π ()) s fun z t => t.2 = s.2 ∧
      if I.Passes key (l.at i) π.chal then z = some (Y (l.at i).attempt + modq (scale π.chal key.2.1)) ∧ Ended Cs l i picks.length B₀ t.1
      else z = none ∧ Phase key I Cs l e picks (i + 1) B₀ t.1 ∧ ∃ r ∈ t.1.records l.coin, Noted key I l e picks (i + 1) r := by
  have lt := (List.getElem?_eq_some_iff.1 hπ).1
  obtain ⟨r, hr, n⟩ := al
  refine (round_answer (book := Prod.fst) (key := key) (I := I) (e := e) (π := π) (G := fun d _ t => t.2 = s.2 ∧ t.1.records = s.1.records ∧
      ∀ j ∈ d, View.answer l i π (number key I l i π) ∈ t.1.called j) (lt.trans_le le) (fun d j rest o u sp k f li => ?_) ⟨rfl, rfl, by simp⟩ ph).bind
    fun _ t ⟨g, pre⟩ => ?_
  · refine All.act (f.key.trans rd.key) (act_answer li hπ lt) ⟨⟨k.1, k.2.1, fun a ha => ?_⟩, .refl _⟩
    by_cases x : a = j
    · simp [x, answered, Book.calls]
    · simpa [answered, Book.calls, Book.put, Book.setMarks, x] using k.2.2 a (by simpa [x] using ha)
  obtain ⟨z, hz⟩ : ∃ z, z = if I.Passes key (l.at i) π.chal then some (Y (l.at i).attempt + modq (scale π.chal key.2.1)) else none := ⟨_, rfl⟩
  refine (ask_all (g.1 ▸ hI) (g.1 ▸ hY) (pre.1.key.trans rd.key) (g.2.1 ▸ hr) n.1 (n.2.2.2.1 i π hπ) (n.2.2.2.2 i le_rfl)
    (fun j hj => g.2.2 j (mem_toList.2 hj)) hz).bind fun x u ⟨hx, hu⟩ => ?_
  generalize hr' : ({ r with verdicts := update r.verdicts i (some z.isSome) } : Record p) = r' at hu
  have a : r'.list = l ∧ r'.verdicts i = some z.isSome := by rw [← hr']; exact ⟨n.1, update_self ..⟩
  have b : u.2 = s.2 ∧ u.1.records l.coin = some r' := by rw [hu]; exact ⟨g.1, update_self ..⟩
  have pre' : Inside key I Cs l e picks picks.length (i + 1) i (i + 1) picks.length B₀ u.1 := by rw [hu]; exact ⟨pre.1.trans (Up.note ..).frame, pre.2⟩
  subst hx
  simp only [Option.join_some]
  by_cases pa : I.Passes key (l.at i) π.chal <;> simp only [pa, if_true, if_false] at hz ⊢ <;> subst hz
  · rw [if_pos (by simp)]
    refine (round_respond (book := Prod.fst) (G := fun _ _ u => u.2 = s.2 ∧ u.1.records l.coin = some r') (fun d j rest o u sp k f li => ?_) b pre').bind
      fun _ u k => (show_all rd true k.2 k.1.2 a.1 a.2).bind fun _ w m => .pure ⟨m.1.1.trans k.1.1, rfl, m.2⟩
    exact All.act (f.key.trans rd.key) (act_respond li) ⟨k, .refl _⟩
  · rw [if_neg (by simp)]
    refine (show_all rd false pre' b.2 a.1 a.2).bind fun _ w m => .pure ⟨m.1.1.trans b.1, rfl, m.2, r', m.1.2, ?_⟩
    rw [← hr']
    exact ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1, fun a ha => (update_of_ne (by omega) ..).trans (n.2.2.2.2 a (by omega))⟩

theorem meets (v : Choices p) (s₀ : Sealed p) : Meets (world H key C Cs Q₀ I Y) (idealHands Cs) H key I Y Cs v s₀ where
  hash x s := All.call fun z hz => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    rw [OutsideTables.hash, lawWith_call] at hu
    rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact ⟨rfl, rfl⟩
  plus e l i s inv k := All.ask k fun z hz => by
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hu
    obtain ⟨a, b⟩ := (plus_mem (key := key)).1 hu
    exact ⟨by simpa only [world, b] using inv, rfl, by simp only [world, b], fun y hy => a y hy, fun _ _ _ _ h => h⟩
  list l s _ inv rd := (list_all rd).mono fun _ _ h => ⟨by simpa only [world, h.1] using inv, congrArg Vault.shifts h.1, h.2⟩
  ahead l e held i B₀ s y π _ inv rd ph al hi lt hy hπ := by
    rw [← List.length_map (f := (·.1))] at hi lt hy hπ ⊢
    exact (ahead_all inv.1 rd ph al hi lt hy hπ).mono fun _ _ h => ⟨by simpa only [world, h.1] using inv, congrArg Vault.shifts h.1, h.2.1, by
      simpa only [world, List.map_append, List.map_singleton] using h.2.2⟩
  test l e held i B₀ s π x _ inv rd ph al le hx := by
    rw [← List.length_map (f := (·.1))] at le ⊢
    exact (test_all inv.1 inv.2 rd ph al le (by simp [hx])).mono fun _ _ h => ⟨by simpa only [world, h.1] using inv, congrArg Vault.shifts h.1, h.2⟩

end OutsideTables.Honest
