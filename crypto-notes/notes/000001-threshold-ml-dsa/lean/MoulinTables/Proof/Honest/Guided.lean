import MoulinTables.Statement.Honest
import Common.Tools.Law
import Common.Tools.Prog

/-! # Runs under a fixed hash and a fixed function for the shifts -/
noncomputable section
namespace MoulinTables.Honest
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {α β : Type}

/-- A function in place of `H₊`. -/
abbrev Guide (p : Profile) := Toss × Listing p × ℕ → Plus
/-- The function agrees with the table. -/
def Ext (G : Guide p) (V : Vault p) : Prop := ∀ x y, V.shifts x = some y → G x = y
def enter {X : Type} (T : X → Option Plus) (x : X) (y : Plus) : X → Option Plus := update T x (some y)
theorem enter_apply {X : Type} (T : X → Option Plus) (x : X) (y : Plus) (z : X) : enter T x y z = if z = x then some y else T z := update_apply ..
def draw (G : Guide p) (V : Vault p) (x : Toss × Listing p × ℕ) : Vault p := { V with shifts := enter V.shifts x (G x) }
variable (H : Bytes → Out) (key : Key)
/-- The vault beside a fixed hash. -/
def beside : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => Vault.answer key x V
/-- Answers for nonces, kits and Commit. -/
abbrev Draws (p : Profile) := (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
/-- The answers are possible ones. -/
def Possible (g : Draws p) : Prop := ∀ x V, (g x V).support ⊆ (Vault.answer key x V).support
/-- The same, where shifts follow the function `G`, and nonces, kits and Commit follow `g`. -/
def steered (G : Guide p) (g : Draws p) : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inr (.plus κ l i), V => pure (G (κ, l, i), draw G V (κ, l, i))
  | .inr (.nonce a b), V => g (.nonce a b) V
  | .inr (.kit a b), V => g (.kit a b) V
  | .inr (.commit a b c), V => g (.commit a b c) V
  | x, V => beside H key x V
abbrev guided (G : Guide p) := steered H key G (Vault.answer key)
theorem fixed_serve (c : Code p α) (V : Vault p) : fixed H (c.serve (keeper key) V) = lawWith (beside H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b V)
  | ask x k ih => cases x with
    | inl x => exact (ih (H x) V).trans (PMF.pure_bind (H x, V) fun r => lawWith (beside H key) (k r.1) r.2).symm
    | inr x => exact congrArg (Vault.answer key x V).bind (funext fun r => ih r.1 r.2)

variable {H key}
theorem Ext.draw {G : Guide p} {V : Vault p} (h : Ext G V) (x) : Ext G (draw G V x) := fun z y e => by
  by_cases hz : z = x
  · subst hz; simpa [Honest.draw, enter_apply] using e
  · exact h z y (by simpa [Honest.draw, enter_apply, hz] using e)
/-- A call either asks for a shift, or keeps the table and is answered alike. -/
theorem plus_or (x : Bytes ⊕ Ask p) : (∃ κ l i, x = .inr (.plus κ l i)) ∨
    ∀ V, (∀ G, guided H key G x V = beside H key x V) ∧ ∀ r ∈ (beside H key x V).support, r.2.shifts = V.shifts := by
  rcases x with x | x
  · exact .inr fun V => ⟨fun _ => rfl, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]⟩
  · cases x
    case plus κ l i => exact .inl ⟨_, _, _, rfl⟩
    all_goals
      refine .inr fun V => ⟨fun _ => rfl, fun r hr => ?_⟩
      simp only [beside, Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      repeat (first | obtain ⟨_, -, hr⟩ := hr)
      all_goals first | rfl | rw [hr]
theorem plus_mem {κ l i} {V : Vault p} {r} : r ∈ (beside H key (.inr (.plus κ l i)) V).support ↔
    (∀ y, V.shifts (κ, l, i) = some y → r.1 = y) ∧ r.2 = { V with shifts := enter V.shifts (κ, l, i) r.1 } := by
  show r ∈ (PMF.map _ (lookUp V.shifts (κ, l, i))).support ↔ _
  rw [PMF.mem_support_map_iff, lookUp]
  cases e : V.shifts (κ, l, i) with
  | none =>
    refine ⟨?_, fun h => ⟨(r.1, _), (PMF.mem_support_map_iff _ _ _).2 ⟨r.1, PMF.mem_support_uniformOfFintype _, rfl⟩, Prod.ext rfl h.2.symm⟩⟩
    rintro ⟨z, hz, rfl⟩
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨nofun, rfl⟩
  | some y =>
    have u : enter V.shifts (κ, l, i) y = V.shifts := funext fun z => by rw [enter_apply]; split <;> simp [*]
    refine ⟨?_, fun h => ⟨(y, V.shifts), (PMF.mem_support_pure_iff _ _).2 rfl, Prod.ext (h.1 y rfl).symm (by rw [h.2, h.1 y rfl, u])⟩⟩
    rintro ⟨z, hz, rfl⟩
    rw [(PMF.mem_support_pure_iff _ _).1 hz]
    exact ⟨fun _ h => Option.some.inj h, by simp only [u]⟩
/-- The ends of a run are those under some function for the shifts. -/
theorem mem_guided {c : Code p α} {V : Vault p} {r} : r ∈ (lawWith (beside H key) c V).support ↔
    ∃ G, Ext G V ∧ r ∈ (lawWith (guided H key G) c V).support := by
  induction c generalizing V with
  | ret a => exact ⟨fun h => ⟨fun x => (V.shifts x).getD 0, fun x y e => by simp [e], h⟩, fun ⟨_, _, h⟩ => h⟩
  | draw l k ih =>
    refine (PMF.mem_support_bind_iff _ _ _).trans ⟨fun ⟨b, hb, h⟩ => ?_, fun ⟨G, e, h⟩ => ?_⟩
    · obtain ⟨G, e, h⟩ := (ih b).1 h
      exact ⟨G, e, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h⟩⟩
    · obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      exact ⟨b, hb, (ih b).2 ⟨G, e, h⟩⟩
  | ask x k ih =>
    refine (PMF.mem_support_bind_iff _ _ _).trans ⟨fun ⟨z, hz, h⟩ => ?_, fun ⟨G, e, h⟩ => ?_⟩
    · obtain ⟨G, e, h⟩ := (ih z.1).1 h
      rcases plus_or (H := H) (key := key) x with ⟨κ, l, i, rfl⟩ | o
      · obtain ⟨a, b⟩ := plus_mem.1 hz
        have g : G (κ, l, i) = z.1 := e _ _ (by rw [b]; simp [enter_apply])
        refine ⟨G, fun w y hw => ?_, (PMF.mem_support_bind_iff _ _ _).2 ⟨z, (PMF.mem_support_pure_iff _ _).2 (Prod.ext g.symm (by rw [b, draw, g])), h⟩⟩
        by_cases hx : w = (κ, l, i)
        · subst hx; exact g.trans (a y hw)
        · exact e w y (by rw [b]; simpa [enter_apply, hx] using hw)
      · exact ⟨G, fun w y hw => e w y ((o V).2 z hz ▸ hw), (PMF.mem_support_bind_iff _ _ _).2 ⟨z, ((o V).1 G).symm ▸ hz, h⟩⟩
    · obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      rcases plus_or (H := H) (key := key) x with ⟨κ, l, i, rfl⟩ | o
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
        exact ⟨_, plus_mem.2 ⟨fun y hy => e _ y hy, rfl⟩, (ih _).2 ⟨G, e.draw _, h⟩⟩
      · have hz' : z ∈ (beside H key x V).support := (o V).1 G ▸ hz
        exact ⟨z, hz', (ih _).2 ⟨G, fun w y hw => e w y ((o V).2 z hz' ▸ hw), h⟩⟩

theorem steered_sub {G : Guide p} {g : Draws p} (hg : Possible key g) {c : Code p α} {V : Vault p} {r}
    (h : r ∈ (lawWith (steered H key G g) c V).support) : r ∈ (lawWith (guided H key G) c V).support := by
  induction c generalizing V with
  | ret a => exact h
  | draw l k ih => obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b h⟩
  | ask x k ih =>
    obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨z, ?_, ih _ h⟩
    rcases x with x | x
    · exact hz
    · cases x <;> first | exact hz | exact hg _ _ hz

variable (C C' : Finset p.Party) (Q : ℕ)
/-- The code of the honest preparers. -/
def parties : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step C C' Q x B
theorem around_eq (A : Adversary p α) : around C C' Q A = A.serve (parties C C' Q) {} := by unfold around; congr 1
variable (H key)
/-- Preparers and vault as one host. -/
def host (G : Guide p) (g : Draws p) := under (steered H key G g) (parties C C' Q)
variable {H key}
theorem mem_honestRun {v : Choices p} {msg msg' : Bytes} {r} : r ∈ (honestRun C C' Q v H key msg msg').support ↔
    ∃ G, (r.1.1, r.1.2, r.2) ∈ (lawWith (host H key C C' Q G (Vault.answer key)) (coordinate C v msg msg') ({}, {})).support := by
  rw [honestRun, fixed_serve, around_eq, mem_guided]
  refine exists_congr fun G => ?_
  rw [lawWith_serve, PMF.mem_support_map_iff, and_iff_right (show Ext G {} from fun _ _ e => by simp at e)]
  exact ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun h => ⟨_, h, rfl⟩⟩

theorem mem_honestRun_of {v : Choices p} {msg msg' : Bytes} {G : Guide p} {g : Draws p} (hg : Possible key g) {r}
    (h : r ∈ (lawWith (host H key C C' Q G g) (coordinate C v msg msg') ({}, {})).support) :
    ((r.1, r.2.1), r.2.2) ∈ (honestRun C C' Q v H key msg msg').support := by
  rw [honestRun, fixed_serve, around_eq, mem_guided]
  refine ⟨G, fun _ _ e => by simp at e, steered_sub hg ?_⟩
  rw [lawWith_serve, PMF.mem_support_map_iff]
  exact ⟨_, h, rfl⟩

/-! ## Facts on all ends -/
variable (H key) (G : Guide p) (g : Draws p)
/-- Each end of the part `m` meets `P`. -/
def All (m : Adversary p α) (s : Book p × Vault p) (P : α → Book p × Vault p → Prop) : Prop :=
  ∀ r ∈ (lawWith (host H key C C' Q G g) m s).support, P r.1 r.2
variable {H key C C' Q G g} {s : Book p × Vault p} {P : α → Book p × Vault p → Prop}
theorem All.pure {a : α} (h : P a s) : All H key C C' Q G g (pure a) s P := fun r hr => by rw [mem_lawWith_pure.1 hr]; exact h
theorem All.bind {m : Adversary p β} {f : β → Adversary p α} {M : β → Book p × Vault p → Prop} (h : All H key C C' Q G g m s M)
    (h' : ∀ b t, M b t → All H key C C' Q G g (f b) t P) : All H key C C' Q G g (m >>= f) s P := fun r hr => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact h' _ _ (h y hy) r hr
theorem All.mono {m : Adversary p α} {P' : α → Book p × Vault p → Prop} (h : All H key C C' Q G g m s P) (i : ∀ a t, P a t → P' a t) :
    All H key C C' Q G g m s P' := fun r hr => i _ _ (h r hr)
theorem All.and {m : Adversary p α} {P' : α → Book p × Vault p → Prop} (h : All H key C C' Q G g m s P) (h' : All H key C C' Q G g m s P') :
    All H key C C' Q G g m s fun a t => P a t ∧ P' a t := fun r hr => ⟨h r hr, h' r hr⟩
theorem All.ask {x : Call p} {P : x.Reply → Book p × Vault p → Prop} {k : Public} (hk : s.1.key = some k)
    (h : ∀ r ∈ (lawWith (steered H key G g) (s.1.act C C' Q k x) s.2).support, P r.1.1 (r.1.2, r.2)) : All H key C C' Q G g (ask x) s P := fun r hr => by
  rw [MoulinTables.ask, lawWith_call] at hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine h z ?_
  have : parties C C' Q (.inr x) s.1 = s.1.act C C' Q k x := by simp only [parties, Book.step, hk]
  exact this ▸ hz
theorem law_hash (x : Bytes) (V : Vault p) : lawWith (steered H key G g) (hash x) V = PMF.pure (H x, V) := lawWith_call ..
theorem law_hashed (x : Bytes) (s) : lawWith (host H key C C' Q G g) (hashed x) s = PMF.pure (H x, s) := by
  rw [hashed, lawWith_call]
  show (lawWith _ ((·, s.1) <$> hash x) s.2).map _ = _
  rw [lawWith_map, law_hash, PMF.pure_map, PMF.pure_map]
/-- Code that calls the hash alone. -/
theorem law_via {σ X : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {f : Bytes → Prog X Y Out}
    (hf : ∀ x s, lawWith h (f x) s = PMF.pure (H x, s)) (c : Common.P α) (s : σ) : lawWith h (c.via f) s = (fixed H c).map (·, s) := by
  induction c with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    show lawWith h (f x >>= fun o => (k o).via f) s = _
    rw [lawWith_seq, hf, PMF.pure_bind]; exact ih _
theorem All.mapM {ι : Type} {f : ι → Adversary p α} {Inv : List ι → List α → Book p × Vault p → Prop} (l done : List ι) (out : List α)
    (step : ∀ d j rest o t, done ++ l = d ++ j :: rest → Inv d o t → All H key C C' Q G g (f j) t fun a u => Inv (d ++ [j]) (o ++ [a]) u)
    (h : Inv done out s) : All H key C C' Q G g (l.mapM f) s fun o u => Inv (done ++ l) (out ++ o) u := by
  induction l generalizing done out s with
  | nil => rw [List.mapM_nil]; exact .pure (by simpa using h)
  | cons j l ih =>
    rw [List.mapM_cons]
    refine (step done j l out s rfl h).bind fun a t i => ?_
    refine (ih (done ++ [j]) (out ++ [a]) (fun d j' rest o t e => step d j' rest o t (by simpa using e)) i).bind fun o u i => .pure ?_
    simpa using i
theorem All.forM {ι : Type} {f : ι → Adversary p Unit} {Inv : List ι → Book p × Vault p → Prop} (l done : List ι)
    (step : ∀ d j rest t, done ++ l = d ++ j :: rest → Inv d t → All H key C C' Q G g (f j) t fun _ u => Inv (d ++ [j]) u)
    (h : Inv done s) : All H key C C' Q G g (l.forM f) s fun _ u => Inv (done ++ l) u := by
  induction l generalizing done s with
  | nil => exact .pure (by simpa using h)
  | cons j l ih =>
    refine (step done j l s rfl h).bind fun a t i => ?_
    simpa using ih (done ++ [j]) (fun d j' rest t e => step d j' rest t (by simpa using e)) i
/-- In a split of the list of a finite set, the entry is a member and new, and each member is done, this entry or still to come. -/
theorem split_toList {ι : Type} {S : Finset ι} {d rest : List ι} {j : ι} (e : [] ++ S.toList = d ++ j :: rest) :
    j ∈ S ∧ j ∉ d ∧ j ∉ rest ∧ (∀ l, l ∈ S ↔ l ∈ d ∨ l = j ∨ l ∈ rest) ∧ ∀ l ∈ d, l ∉ rest := by
  have n := S.nodup_toList
  have m (l : ι) : l ∈ S ↔ l ∈ d ∨ l = j ∨ l ∈ rest := by rw [← mem_toList, ← List.nil_append S.toList, e]; simp
  rw [← List.nil_append S.toList, e, List.nodup_append, List.nodup_cons] at n
  exact ⟨(m j).2 (.inr (.inl rfl)), fun h => n.2.2 j h j (by simp) rfl, n.2.1.1, m, fun l hl hr => n.2.2 l hl l (by simp [hr]) rfl⟩

/-! ## Calls after the stock -/
/-- The calls that serve a list. -/
def Late : Bytes ⊕ Call p → Prop
  | .inl _ | .inr (.list ..) | .inr (.step ..) | .inr (.ask _) | .inr (.reclaim ..) => True
  | .inr (.plus _ l i) => i < l.positions.length
  | _ => False
/-- Shifts were drawn for positions of their lists alone. -/
def Tidy (V : Vault p) : Prop := ∀ κ l i, V.shifts (κ, l, i) ≠ none → i < l.positions.length
variable (G) in
/-- The secrets stay, drawn shifts stay, and signed messages stay. -/
structure Keeps (s t : Book p × Vault p) : Prop where
  (nonces : t.2.nonces = s.2.nonces) (kits : t.2.kits = s.2.kits) (coins : t.2.coins = s.2.coins)
  (drawn : ∀ x, s.2.shifts x ≠ none → t.2.shifts x ≠ none) (ext : Ext G s.2 → Ext G t.2) (signed : s.1.signed ⊆ t.1.signed)
  tidy : Tidy s.2 → Tidy t.2
theorem Keeps.refl (s : Book p × Vault p) : Keeps G s s := ⟨rfl, rfl, rfl, fun _ h => h, id, List.Subset.refl _, id⟩
theorem Keeps.trans {s t u : Book p × Vault p} (a : Keeps G s t) (b : Keeps G t u) : Keeps G s u :=
  ⟨b.nonces.trans a.nonces, b.kits.trans a.kits, b.coins.trans a.coins, fun x h => b.drawn x (a.drawn x h), b.ext ∘ a.ext, List.Subset.trans a.signed b.signed,
    b.tidy ∘ a.tidy⟩
/-- The calls of the vault that change no secret. -/
def Quiet : Bytes ⊕ Ask p → Prop
  | .inl _ | .inr (.complete _) | .inr (.mask ..) | .inr (.verdict ..) => True
  | .inr (.plus _ l i) => i < l.positions.length
  | _ => False
theorem quiet_keeps (B : Book p) {c : Code p α} (hc : Only Quiet c) (V : Vault p) :
    ∀ r ∈ (lawWith (steered H key G g) c V).support, Keeps G (B, V) (B, r.2) := by
  induction c generalizing V with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .refl _
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hc b hb) V r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine Keeps.trans ?_ (ih _ (hc.2 _) _ r hr)
    rcases x with x | x
    · rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact .refl _
    · cases x <;> first | exact hc.1.elim | rw [(PMF.mem_support_pure_iff _ _).1 hz]
      · exact ⟨rfl, rfl, rfl, fun x h => by simp only [draw, enter_apply]; split <;> simp [h], fun e => e.draw _, List.Subset.refl _,
          fun t κ l i h => by
            simp only [draw, enter_apply] at h
            split at h
            · next e => cases e; exact hc.1
            · exact t κ l i h⟩
      all_goals exact .refl _

section Only
variable {X : Type} {R : X → Type} {T : X → Prop}
theorem only_bind {c : Prog X R α} {f : α → Prog X R β} (h : Only T c) (hf : ∀ a, Only T (f a)) : Only T (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_pure (a : α) : Only T (pure a : Prog X R α) := trivial
theorem only_map {c : Prog X R α} (f : α → β) (h : Only T c) : Only T (f <$> c) := only_bind h fun _ => trivial
theorem only_call {x : X} (h : T x) : Only T (call x : Prog X R (R x)) := ⟨h, fun _ => trivial⟩
theorem only_forM {f : α → Prog X R Unit} (h : ∀ a, Only T (f a)) (l : List α) : Only T (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact only_bind (h a) fun _ => ih
theorem only_mapM {f : α → Prog X R β} (h : ∀ a, Only T (f a)) (l : List α) : Only T (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; trivial
  | cons a l ih => rw [List.mapM_cons]; exact only_bind (h a) fun _ => only_bind ih fun _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog X R β} (h : ∀ a, Only T (f a)) : Only T (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact only_bind (h 0) fun _ => only_bind (ih fun a => h _) fun _ => trivial
theorem leaves_bind {P : β → Prop} (c : Prog X R α) (f : α → Prog X R β) : Leaves P (c >>= f) ↔ Leaves (fun a => Leaves P (f a)) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem leaves_all {P : α → Prop} (c : Prog X R α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
end Only
theorem pick_quiet (k : Public) (l : Listing p) (κ i) : Only Quiet (pick k l κ i) := by
  unfold pick; split
  · trivial
  · next x e =>
    exact only_bind (only_call (List.getElem?_eq_some_iff.1 e).1) fun _ => only_bind (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial)
      fun _ => only_map _ (only_each fun _ => only_map _ (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial))
/-- Code that changes no secret and keeps the signed messages. -/
def Calm (B : Book p) (c : Code p (α × Book p)) : Prop := Only Quiet c ∧ Leaves (fun r => B.signed ⊆ r.2.signed) c
theorem Calm.ite {B : Book p} {a b : Code p (α × Book p)} {c : Prop} [Decidable c] (ha : Calm B a) (hb : Calm B b) : Calm B (if c then a else b) := by
  split <;> assumption
theorem Calm.elim {B : Book p} {a : Code p (α × Book p)} {f : β → Code p (α × Book p)} {o : Option β} (ha : Calm B a) (hf : ∀ x, Calm B (f x)) :
    Calm B (o.elim a f) := by cases o; exacts [ha, hf _]
theorem Calm.bind {B : Book p} {c : Code p β} {f : β → Code p (α × Book p)} (hc : Only Quiet c) (hf : ∀ x, Calm B (f x)) : Calm B (c >>= f) :=
  ⟨only_bind hc fun x => (hf x).1, (leaves_bind _ _).2 (leaves_all _ fun x => (hf x).2)⟩
theorem act_late (k : Public) (B : Book p) {x : Call p} (hx : Late (.inr x)) : Calm B (B.act C C' Q k x) := by
  have r := List.Subset.refl B.signed
  cases x <;> first | exact hx.elim | simp only [Book.act]
  · exact ⟨only_map _ (only_call hx), fun _ => r⟩
  · exact .ite (.ite ⟨only_map _ (only_call trivial), fun _ => List.subset_cons_self _ _⟩ ⟨trivial, r⟩) ⟨trivial, r⟩
  · exact .elim ⟨trivial, r⟩ fun o => .ite (.bind (only_mapM (pick_quiet _ _ _) _) fun _ => .ite ⟨trivial, r⟩ (.elim ⟨trivial, r⟩ fun _ =>
      .ite (.bind (only_mapM (fun x : Position × MoulinCores.Chal => show Only Quiet (vault (.mask x.1.attempt x.1.kit x.2)) from only_call trivial) _)
        fun _ => ⟨trivial, r⟩) ⟨trivial, r⟩)) ⟨trivial, r⟩
  · refine .elim ⟨trivial, r⟩ fun _ => ?_
    split
    · exact .ite ⟨only_map _ (only_call trivial), fun _ => r⟩ ⟨trivial, r⟩
    · exact ⟨trivial, r⟩
  · refine ⟨trivial, ?_⟩
    show B.signed ⊆ Book.signed _
    split
    · split_ifs <;> exact r
    · exact r
/-- Calls that serve a list keep the secrets. -/
theorem All.late {m : Adversary p α} (hm : Only Late m) (s) : All H key C C' Q G g m s fun _ t => Keeps G s t := by
  induction m generalizing s with
  | ret a => exact .pure (.refl _)
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hm b hb) s r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine Keeps.trans ?_ (ih _ (hm.2 _) _ r hr)
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    rcases x with x | x
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      rw [law_hash] at hw; rw [(PMF.mem_support_pure_iff _ _).1 hw]; exact .refl _
    · simp only [parties, Book.step] at hy
      split at hy
      · obtain ⟨a, b⟩ := act_late (C := C) (C' := C') (Q := Q) _ s.1 hm.1
        exact { quiet_keeps s.1 a s.2 y hy with signed := lawWith_leaves b _ y hy }
      · cases x <;> first | exact hm.1.elim | (rw [mem_lawWith_pure.1 hy]; exact .refl _)

end MoulinTables.Honest
