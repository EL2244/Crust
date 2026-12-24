import MoulinTables.Proof.Two.Engine.Layer.Named
import MoulinCores.Proof.Joined.Games

/-! # The common program over the tables is the game of the translated adversary -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open MoulinCores (coupled_maps coupled_binds)
open Late (law_each law_look)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
variable {α β σ τ : Type}

variable (V) in
abbrev Kept := Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays}
abbrev Kept.Ans : Kept V → Type := Two (fun _ => Out) fun x => x.1.Reply (p.Party → F.Mac) Build.Post.Ans
abbrev Hand := Prog (Kept V ⊕ L.Ask) (Two Kept.Ans Layers.Ask.Ans)
abbrev Notes := L.Rings × (p.Party → ℕ) × (p.Party → ℕ → Option F.Dg)
def out (x : F.Turn C C' V.Post) (h : x.Stays := by trivial) : Hand L (x.Reply (p.Party → F.Mac) Build.Post.Ans) :=
  call (R := Two Kept.Ans Layers.Ask.Ans) (.inl (.inr ⟨x, h⟩))
def own (z : L.Ask) : Hand L z.Ans := call (R := Two Kept.Ans Layers.Ask.Ans) (.inr z)
def padding (k : L.Ring) (j : p.Party) : Option (Message F.R) → Hand L (Option (Message F.R))
  | some ⟨l, u⟩ => (fun pads => some ⟨l, u + (l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (pads i), 0)⟩) <$> L.pads (own L) k j l
  | none => pure none
/-- The code of the translator. -/
def hand : (x : Move L) → Notes L → Hand L (x.Ans × Notes L)
  | .inl z, k => (·, k) <$> call (R := Two Kept.Ans Layers.Ask.Ans) (.inl (.inl z))
  | .inr ⟨.hash z, _⟩, k => (·, k) <$> out L (.hash z)
  | .inr ⟨.key a b c, _⟩, k => (·, k) <$> out L (.key a b c)
  | .inr ⟨.start j x, _⟩, (k, t, u) => (fun b : Option (F.Dg × (p.Party → F.Mac)) =>
      (b, k, t, match b, x with | some b, .inl _ => update u j (update (u j) (t j) (some b.1)) | _, _ => u)) <$> out L (.start j x)
  | .inr ⟨.collect j n _, _⟩, (k, t, u) => do
    let ρ ← each F.most fun a => each p.N fun l => (u j n).elim (pure 0) fun rid => L.parts (own L) (k.at l) l (F.name rid a)
    (·, k, t, u) <$> out L (.collect j n fun a g l => if g ∈ C then ρ a l g l else ρ a g g l)
  | .inr ⟨.show j n i y, _⟩, k => (·, k) <$> out L (.show j n i y)
  | .inr ⟨.engine (.inl z), _⟩, k => (·, k) <$> out L (.engine z)
  | .inr ⟨.engine (.inr z), _⟩, k => (·, k) <$> own L z
  | .inr ⟨.draw j, _⟩, (k, t, u) => do
    let g : Option F.Dg ← out L (.draw j)
    let t := if g.isSome then update t j (t j + 1) else t
    if g.isSome ∧ k j = none then
      let r : L.Ring ← each p.N fun l => out L (.engine (.stream j (Layers.pair j l) L.label))
      pure (g, update k j (some fun l => if l ∈ C then r l else none), t, u)
    else pure (g, k, t, u)
  | .inr ⟨.commit j a, _⟩, k => do pure (← padding L (k.1.at j) j (← out L (.commit j a)), k)
  | .inr ⟨.late x, _⟩, k => do
    let r : x.Reply × Option (Message F.R) ← out L (.late x)
    (Layers.sender x).elim (pure (r, k)) fun j => (fun m => ((r.1, m), k)) <$> padding L (k.1.at j) j r.2
def noted (t : p.Party → ℕ) (u : p.Party → ℕ → Option F.Dg) (j : p.Party) : Option (F.Dg × (p.Party → F.Mac)) → F.Order ⊕ Bytes → p.Party → ℕ → Option F.Dg
  | some b, .inl _ => update u j (update (u j) (t j) (some b.1)) | _, _ => u
theorem hand_start (j x hx k t u) : hand L (.inr ⟨.start j x, hx⟩) (k, t, u) = (fun b => (b, k, t, noted t u j b x)) <$> out L (.start j x) :=
  congrArg (· <$> out L (.start j x)) (funext fun b => by cases b <;> cases x <;> rfl)
theorem unpadded_eq (P : L.Player α) : L.unpadded P = aside L.law (Prod.fst <$> P.serve (hand L) (fun _ => none, 0, fun _ _ => none)) := by
  rw [Layers.unpadded]; congr 3

variable {L} (N : ℕ) (key : Key) (υ : F.Dg → F.Rounds)
def hostS : (x : Kept V) → F.Home → F.Code V.Call (Outer.Ans V.O.Ans) (x.Ans × F.Home)
  | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnWith ν N (keyedPorts V) key υ x.1 s
section Hosts
variable (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) (g : (z : A L) → AV L z)
def H₀ : (c : (V.Call ⊕ Bytes) ⊕ Wire.Table F.R) → τ → PMF (Two (Two (Outer.Ans V.O.Ans) fun _ => Out) Table.Val c × τ)
  | .inl (.inl c), t => h c t | .inl (.inr z), t => .pure (gH g z, t) | .inr z, t => .pure (gT g z, t)
def GI : (c : Kept V ⊕ L.Ask) → F.Home × τ → PMF (Two Kept.Ans Layers.Ask.Ans c × F.Home × τ)
  | .inl c, s => under (H₀ h g) (hostS ν N key υ) c s
  | .inr z, s => .pure (gA g z, s)
theorem port₀ (x : V.Game α) (t : τ) : lawWith (H₀ h g) (port x) t = lawWith h x t := by
  rw [port, lawWith_via]; simp only [lawWith_call]; rfl
theorem law_out (x hx) (s : F.Home) (t : τ) : lawWith (GI ν N key υ h g) (out L x hx) (s, t) =
    (lawWith (H₀ h g) (turnWith ν N (keyedPorts V) key υ x s) t).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem law_own (z) (s : F.Home × τ) : lawWith (GI ν N key υ h g) (own L z) s = .pure (gA g z, s) := lawWith_call ..
theorem law_padding (k j m) (s : F.Home × τ) : lawWith (GI ν N key υ h g) (padding L k j m) s = .pure (topped g k j m, s) := by
  rcases m with _ | ⟨l, u⟩
  · rfl
  · rw [padding, lawWith_map, law_pads g s (law_own ν N key υ h g · s), PMF.pure_map]; rfl
theorem law_sendI (m : Mine F.R) (j chals t A y l) (s : τ) : lawWith (H₀ h g) (m.send C j chals t A y l) s = .pure (sendI (C := C) g m j chals t A y l, s) :=
  Late.law_send C (H := H₀ h g) (T := gT g) (fun _ _ => rfl) s ..
theorem with_commit (j n) (s : F.Home) (t : τ) : lawWith (H₀ h g) (turnWith ν N (keyedPorts V) key υ (.commit j n) s) t = if Commits N s j n then
    (ν ((s.mine j).shares j n)).map fun y => let a : Aside F.R := fun i => (gT g (.keys n) i).2.2
      ((some ⟨.commit n, sendI (C := C) g (s.mine j) j [] a key.1.2 y (.commit n)⟩, committed s j n ((s.mine j).bunch C j a n)), t)
    else .pure ((none, s), t) := by
  simp only [turnWith]
  by_cases c : Commits N s j n
  · rw [if_pos c, if_pos (show _ ∧ _ from c), lawWith_sample_seq]
    refine congrArg _ (funext fun y => ?_)
    rw [lawWith_seq, aside', lawWith_map, law_look (H := H₀ h g) (T := gT g) fun _ _ => rfl, PMF.pure_map, PMF.pure_bind, lawWith_seq, law_sendI,
      PMF.pure_bind]; rfl
  · rw [if_neg c, if_neg (show ¬ (_ ∧ _) from c)]; rfl
theorem with_late (x) (s : F.Home) (t : τ) : lawWith (H₀ h g) (turnWith ν N (keyedPorts V) key υ (.late x) s) t =
    (lateV g N key s x fun j c l => sendI (C := C) g (s.mine j) j c 0 key.1.2 0 l).map (·, t) := by
  simp only [turnWith, Frame.turn, lateV]
  split_ifs with c
  · rw [lawWith_seq, law_beside key g fun _ _ => rfl, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [comp_apply, note_eq c.1]
    rcases sends r.1.2 x r.1.1 with _ | ⟨j, l⟩
    · simp only [PMF.pure_map]; rfl
    · simp only []
      rw [lawWith_seq, law_beside key g fun _ _ => rfl, PMF.bind_map, PMF.map_comp]
      refine congrArg _ (funext fun y => ?_)
      rw [comp_apply, lawWith_map, law_sendI, PMF.pure_map]; rfl
  · simp only [PMF.pure_map]; rfl
end Hosts

variable (a : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)) (κ κ₀ : (F.setting C C').KeyName → L.Secret) (g : (z : A L) → AV L z)
theorem keyed_eq : keyedPorts V = behind (fun y => y) (keyedPorts V).pass := rfl
def runsOf (s : F.Home) : p.Party → ℕ → Option F.Dg := fun j n => (s.runs j n).map (·.1)
def RelI (x : (F.Home × L.Rings) × Set p.Party × σ) (y : Notes L × F.Home × Set p.Party × σ) : Prop :=
  y.1 = (mask x.1.2, x.1.1.salts, runsOf x.1.1) ∧ y.2.2 = x.2 ∧ Inv x.1.1 x.1.2 x.2.1 ∧ ∃ π φ, y.2.1 = repair x.1.1 π φ ∧ Fits g x.1.1 x.1.2 x.2.1 π φ
theorem each_beside {Q Q' γ υ : Type} {Y : Q → Type} {Y' : Q' → Type} {G : (x : Q) → υ × τ → PMF (Y x × υ × τ)} {h : (x : Q') → τ → PMF (Y' x × τ)} {s : υ}
    {n : ℕ} {f : Fin n → Prog Q Y γ} {f' : Fin n → Prog Q' Y' γ} (e : ∀ i t, lawWith G (f i) (s, t) = (lawWith h (f' i) t).map fun r => (r.1, s, r.2)) (t : τ) :
    lawWith G (each n f) (s, t) = (lawWith h (each n f') t).map fun r => (r.1, s, r.2) := by
  induction n generalizing t with
  | zero => rw [each_zero, each_zero, lawWith_pure, lawWith_pure, PMF.pure_map]
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq, lawWith_seq, e, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [comp_apply, lawWith_seq, lawWith_seq, ih fun i => e i.succ, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun u => by rw [comp_apply, lawWith_pure, lawWith_pure, PMF.pure_map])
theorem law_post (z : V.Post) (s : F.Home) (t : τ) (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) :
    lawWith (GI ν N key υ h g) (out L (.engine z)) (s, t) = (lawWith h (call z.call) t).map fun r => (r.1, s, r.2) := by
  refine (law_out ν N key υ h g (.engine z) trivial s t).trans ?_
  simp only [turnWith, Frame.turn, lawWith_map, port₀]
  exact PMF.map_comp ..
theorem law_streams' (j) (s : F.Home) (t : τ) (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) :
    lawWith (GI ν N key υ h g) (each p.N fun l => out L (.engine (.stream j (Layers.pair j l) L.label))) (s, t) =
      (lawWith h (reads L j) t).map fun r => (r.1, s, r.2) := each_beside (fun l t => law_post ν N key υ g (.stream j (Layers.pair j l) L.label) s t h) t

/-- The two sides agree on a move. -/
def Agree (x : F.Turn C C' L.Post) : Prop := ∀ hx : L.Allows x, ∀ {s k D π φ} (u : σ), Inv s k D → Fits g s k D π φ →
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ RelI g (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 (common a κ₀ g N key s k D u (tables ν g) x)
      (lawWith (GI ν N key υ (sh a κ) g) (hand L (.inr ⟨x, hx⟩) (mask k, s.salts, runsOf s)) (repair s π φ, D, u))
theorem rel_same {s : F.Home} {k : L.Rings} {D π φ} (h : Inv s k D) (f : Fits g s k D π φ) (u : σ) :
    RelI g ((s, k), D, u) ((mask k, s.salts, runsOf s), repair s π φ, D, u) := ⟨rfl, rfl, h, π, φ, rfl, f⟩
theorem agree_hash (z) : Agree ν N key υ a κ κ₀ g (.hash z) := by
  intro hx s k D π φ u h f
  rw [common_eq (h := trivial), turn_hash, hand, lawWith_map]; erw [law_out]
  simp only [turnWith, Frame.turn, lawWith_map, law_look (H := H₀ (sh a κ) g) (T := gT g) fun _ _ => rfl, PMF.pure_map]
  exact Coupled.pure ⟨rfl, rel_same g h f u⟩
theorem agree_key (named ring gram) : Agree ν N key υ a κ κ₀ g (.key named ring gram) := by
  intro hx s k D π φ u h f
  rw [common_eq (h := trivial), turn_key, hand, lawWith_map]; erw [law_out]; rw [turnWith, keyed_eq, law_key a κ N key _ _ (port₀ _ g)]
  · by_cases e : s.desk.book.keyed
    · rw [if_pos e, if_pos (show (repair s π φ).desk.book.keyed from e), PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, rel_same g h f u⟩
    · rw [if_neg e, if_neg (show ¬ (repair s π φ).desk.book.keyed from e), PMF.map_comp, PMF.map_comp]
      exact coupled_maps _ fun _ _ => ⟨rfl, rfl, rfl, h, π, φ, rfl, f⟩
  · nofun
theorem agree_draw (j) : Agree ν N key υ a κ κ₀ g (.draw j) := by
  intro hx s k D π φ u h f
  rw [common_eq (h := trivial), turn_draw, hand, lawWith_seq]; erw [law_out]; rw [turnWith, keyed_eq, law_draw a κ N key _ _ (port₀ _ g)]
  swap; · nofun
  by_cases e : s.desk.book.key = none
  · rw [if_pos e, if_pos (show (repair s π φ).desk.book.key = none from e), PMF.pure_map, PMF.pure_bind, if_neg (by simp)]
    exact Coupled.pure ⟨rfl, rel_same g h f u⟩
  rw [if_neg e, if_neg (show ¬ (repair s π φ).desk.book.key = none from e), PMF.map_comp, PMF.bind_map]
  refine coupled_binds _ fun r _ => ?_
  have i := h.fades (busy_drew j r.1)
  have b : drew (repair s π φ) j r.1 = repair (drew s j r.1) π φ := by unfold drew; split_ifs <;> rfl
  have f' : Fits g (drew s j r.1) k D π φ := f.fades (by unfold drew; split_ifs <;> exact fun _ _ => id)
  have t : (if Option.isSome r.1 then update s.salts j (s.salts j + 1) else s.salts) = (drew s j r.1).salts := by unfold drew; split_ifs <;> rfl
  have o : runsOf s = runsOf (drew s j r.1) := by unfold drew; split_ifs <;> rfl
  have m : mask k j = none ↔ k j = none := Option.map_eq_none_iff
  simp only [comp_apply]
  by_cases c : Option.isSome r.1 ∧ k j = none
  · rw [if_pos c, if_pos ⟨c.1, m.2 c.2⟩, lawWith_seq]; erw [law_streams']; rw [if_pos c.1 (t := insert j D), law_reads a κ (Set.mem_insert ..), PMF.map_comp, PMF.bind_map]
    exact coupled_maps _ fun q _ => ⟨rfl, Prod.ext (mask_update κ κ₀ k j q.1).symm (Prod.ext t o), rfl,
      i.grow (by simp) fun l e => by by_cases d : l = j <;> simp [d, e], π, φ, b, (f'.read i c.2 _).grow j⟩
  · rw [if_neg c, if_neg (show ¬ (Option.isSome r.1 ∧ mask k j = none) from fun e => c ⟨e.1, m.1 e.2⟩)]
    refine Coupled.pure ⟨rfl, Prod.ext rfl (Prod.ext t o), rfl, ?_, π, φ, b, ?_⟩ <;> dsimp only <;> split_ifs with d
    exacts [i.grow (fun e => c ⟨d, e⟩) fun _ e => e, i, f'.grow j, f']
theorem agree_start (j x) : Agree ν N key υ a κ κ₀ g (.start j x) := by
  intro hx s k D π φ u h f
  rw [common_eq (h := trivial), turn_start, hand_start, lawWith_map]; erw [law_out]; rw [turnWith, keyed_eq, law_start a κ N key _ _ (port₀ _ g)]
  swap; · nofun
  by_cases e : s.fixed ∧ s.desk.book.key ≠ none
  · rw [if_pos e, if_pos (show (repair s π φ).fixed ∧ (repair s π φ).desk.book.key ≠ none from e), PMF.map_comp, PMF.map_comp]
    refine coupled_maps _ fun r _ => ⟨rfl, ?_, rfl, h.fades fun l b => book_began (s := s) j r.1 x ▸ b, π, φ, ?_,
      f.fades fun l n b => book_began (s := s) j r.1 x ▸ b⟩ <;> rcases r with ⟨_ | b, u⟩ <;> cases x <;> try rfl
    refine Prod.ext rfl (Prod.ext rfl (funext fun l => funext fun n => ?_))
    simp only [comp_apply, runsOf, began, noted]
    by_cases d : l = j
    · subst d; by_cases d : n = s.salts l <;> simp [d, runsOf]
    · simp [d, runsOf]
  · rw [if_neg e, if_neg (show ¬ ((repair s π φ).fixed ∧ (repair s π φ).desk.book.key ≠ none) from e), PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rel_same g h f u⟩
theorem agree_collect (j n ρ) : Agree ν N key υ a κ κ₀ g (.collect j n ρ) := by
  intro hx s k D π φ u h f
  rw [common_eq (h := trivial), turn_collect, hand, lawWith_seq]
  rcases e : s.runs j n with _ | r
  · rw [law_each (v := 0) fun _ => law_each (v := 0) fun _ => by simp only [runsOf, e]; rfl, PMF.pure_bind, lawWith_map]; erw [law_out]
    rw [turnWith, keyed_eq, law_collect a κ N key _ _ (port₀ _ g), show (repair s π φ).runs j n = none from e]
    · simp only [Option.elim, PMF.pure_map]; exact Coupled.pure ⟨rfl, rel_same g h f u⟩
    · nofun
  rw [law_each fun i => law_each fun l => by
      simp only [runsOf, e, Option.map_some, Option.elim]; exact law_parts g _ (law_own ν N key υ _ g · _) _ l _,
    PMF.pure_bind, lawWith_map]; erw [law_out]
  rw [turnWith, keyed_eq, law_collect a κ N key _ _ (port₀ _ g), show (repair s π φ).runs j n = some r from e]
  swap; · nofun
  simp only [Option.elim, PMF.map_comp]
  refine coupled_maps _ fun o _ => ?_
  simp only [comp_apply]
  split_ifs with c
  · rcases o with ⟨_ | out, o⟩
    · exact ⟨rfl, rel_same g h f _⟩
    · obtain ⟨π', φ', b, f'⟩ := f.took N h c j r out ρ
      exact ⟨rfl, rfl, rfl, h.took N c .., π', φ', b, f'⟩
  · exact ⟨rfl, rel_same g h f _⟩
theorem agree_commit (j n) : Agree ν N key υ a κ κ₀ g (.commit j n) := by
  intro hx s k D π φ u h f
  rw [common_commit, hand, lawWith_seq]; erw [law_out]; rw [with_commit]
  by_cases c : Commits N s j n
  · rw [if_pos c, if_pos (show Commits N (repair s π φ) j n from c), PMF.map_comp, PMF.bind_map]
    simp only [comp_def, lawWith_seq, law_padding, PMF.pure_bind, lawWith_pure]
    have e (y) := commit_eq ν g key (s := s) (π := π) (h.reads (.inl ⟨_, c.busy⟩)).1 (f.2 j n c.busy) y
    refine (PMF.map_comp (p := ν ((s.mine j).shares j n)) ..) ▸ coupled_maps _ fun y _ => ⟨(e y).1, rfl, rfl, h.fades (busy_committed j n _), π, φ, (e y).2,
      f.fades fun l m b => (marks_counted s.desk.book n).1 ▸ b⟩
  · rw [if_neg c, if_neg (show ¬ Commits N (repair s π φ) j n from c), PMF.pure_map, PMF.pure_bind]
    exact Coupled.pure ⟨rfl, rel_same g h f u⟩
theorem showed_repair (s : F.Home) (π φ j n i b) :
    showed C N (repair s π φ) j n i b = ((showed C N s j n i b).1, repair (showed C N s j n i b).2 π φ) := by
  by_cases c : ∃ a ∈ s.desk.sentAt j n i, b = (s.mine j).keys a true
  · rw [showed, showed, if_pos c, if_pos (show ∃ a ∈ (repair s π φ).desk.sentAt j n i, b = ((repair s π φ).mine j).keys a true from c)]; rfl
  · rw [showed, showed, if_neg c, if_neg (show ¬ ∃ a ∈ (repair s π φ).desk.sentAt j n i, b = ((repair s π φ).mine j).keys a true from c)]
theorem agree_show (j n i b) : Agree ν N key υ a κ κ₀ g (.show j n i b) := by
  intro hx s k D π φ u h f
  have e (s' : F.Home) : lawWith (H₀ (sh a κ) g) (turnWith ν N (keyedPorts V) key υ (.show j n i b) s') (D, u) = .pure (showed C N s' j n i b, D, u) := rfl
  have t : (showed C N s j n i b).2.salts = s.salts ∧ runsOf (showed C N s j n i b).2 = runsOf s := by unfold showed; split_ifs <;> exact ⟨rfl, rfl⟩
  have h' := h.fades (fades_showed (C := C) N j n i b).1
  have f' := f.fades (fades_showed (C := C) N j n i b).2
  rw [common_eq (h := trivial), turn_show, hand, lawWith_map]; erw [law_out]; rw [e, showed_repair, PMF.pure_map, PMF.pure_map, ← t.1, ← t.2]
  generalize showed C N s j n i b = y at h' f' ⊢
  exact Coupled.pure ⟨rfl, rel_same g h' f' u⟩
def top (k : L.Rings) (x : Two.Call p) (m : Option (Message F.R)) : Option (Message F.R) := (Layers.sender x).elim m fun j => topped g (k.at j) j m
theorem hand_late (x hx) (y : Notes L) (s : F.Home) (t : τ) (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ)) :
    lawWith (GI ν N key υ h g) (hand L (.inr ⟨.late x, hx⟩) y) (s, t) =
      (lateV g N key s x fun j c l => sendI (C := C) g (s.mine j) j c 0 key.1.2 0 l).map fun r => (((r.1.1, top g y.1 x r.1.2), y), r.2, t) := by
  rw [hand, lawWith_seq]; erw [law_out]; rw [with_late, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  simp only [comp_apply, top]
  cases Layers.sender x
  · rfl
  · rw [Option.elim, lawWith_map, law_padding, PMF.pure_map]; rfl
theorem agree_late (x) : Agree ν N key υ a κ κ₀ g (.late x) := by
  intro hx s k D π φ u h f
  rw [common_late, hand_late]
  refine Coupled.map ((late_coupled g N key (s := s) (s' := repair s π φ) x ⟨rfl, rfl⟩ (φ := top g (mask k) x)
    (by simp only [top]; cases Layers.sender x <;> rfl) fun j c l b d n => ?_).mono (fun r r' e => ?_) le_rfl le_rfl)
  · simp only [top, d, Option.elim]
    refine send_eq ν g (h.reads b).1 k (s.mine j) (φ j) c 0 0 key.1.2 0 l rfl ?_
    cases l <;> first | exact (n _ rfl).elim | rfl
  · obtain ⟨m, s₁⟩ := r; obtain ⟨m', s₂⟩ := r'
    rcases e with ⟨e, ⟨rfl, rfl⟩ | ⟨B, W, q, rfl, rfl⟩⟩
    · exact ⟨e, rel_same g h f u⟩
    · exact ⟨e, rel_same g (s := later s B W) (h.fades q.1) (f.fades q.2) u⟩
theorem agree_engine (z) : Agree ν N key υ a κ κ₀ g (.engine z) := by
  intro hx s k D π φ u h f
  rcases z with z | z
  · rw [common_eq (h := trivial), turn_post (h := hx), hand, lawWith_map]; erw [law_out]
    simp only [turnWith, Frame.turn, lawWith_map, port₀]
    rw [show lawWith (sh a κ) ((keyedPorts V).pass z) (D, u) = _ from (lawWith_call ..).trans (sh_post a κ hx D u), PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact coupled_maps _ fun _ _ => ⟨rfl, rel_same g h f _⟩
  · rw [common_eq (h := trivial), turn_ask, hand, lawWith_map, law_own, PMF.pure_map]; exact Coupled.pure ⟨rfl, rel_same g h f u⟩
theorem agree (x) : Agree ν N key υ a κ κ₀ g x := by
  cases x with
  | fix | read => exact fun hx => hx.elim
  | hash => exact agree_hash ν N key υ a κ κ₀ g _
  | key => exact agree_key ν N key υ a κ κ₀ g _ _ _
  | draw => exact agree_draw ν N key υ a κ κ₀ g _
  | start => exact agree_start ν N key υ a κ κ₀ g _ _
  | collect => exact agree_collect ν N key υ a κ κ₀ g _ _ _
  | commit => exact agree_commit ν N key υ a κ κ₀ g _ _
  | «show» => exact agree_show ν N key υ a κ κ₀ g _ _ _ _
  | late => exact agree_late ν N key υ a κ κ₀ g _
  | engine => exact agree_engine ν N key υ a κ κ₀ g _

/-! ## The whole run -/
section Whole
open MoulinCores.Run.Swap (lift aside_serve)
variable (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ))
abbrev Far (L : Layers V) := ((V.Call ⊕ Bytes) ⊕ Wire.Table F.R) ⊕ L.Ask
abbrev Far.Ans : Far L → Type := Two (Two (Two (Outer.Ans V.O.Ans) fun _ => Out) Table.Val) Layers.Ask.Ans
def bodyI (P : KeyShown → L.Player (Bytes × Sig)) : Prog (Far L) Far.Ans Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → F.Rounds))
  let r ← (Prod.fst <$> (P w).serve (hand L) (fun _ => none, 0, fun _ _ => none)).serve (lift (hostS ν N key υ)) { fixed := True }
  (last key r.1 r.2.desk.book).via fun c => call (R := Far.Ans) (.inl c)
theorem entered_serve (X : KeyedPlayer V α) {k} (e₁ : ∀ z s, k (.inl z) s = (·, s) <$> hashed z)
    (e₂ : ∀ x s, k (.inr x) s = turnWith ν N (keyedPorts V) key υ x s) : (entered X).serve k {} = X.serve (hostS ν N key υ) { fixed := True } := by
  rw [entered, serve_seq, serve_call, e₂]
  refine Eq.trans (congrArg (· >>= _) (if_neg id)) ((serve_via ..).trans ?_)
  congr 1
  funext x s
  cases x <;> refine (serve_call ..).trans ?_
  exacts [e₁ .., e₂ ..]
theorem shown_eq (P : KeyShown → L.Player (Bytes × Sig)) : (onKeysShown N ν fun w => L.unpadded (P w)) =
    aside (fun _ => unif Out) (aside Table.law (aside L.law (bodyI ν N P))) := by
  rw [onKeysShown, playShown, bodyI]
  simp only [MoulinCores.Joined.aside_sample]
  congr 3; funext key; congr 1; funext w; congr 1; funext υ
  rw [← aside_bind, ← aside_serve, ← unpadded_eq, entered_serve ν N key υ _ (fun _ _ => rfl) fun _ _ => rfl]; rfl
def Hi : (c : Far L) → τ → PMF (c.Ans × τ) | .inl c, t => H₀ h g c t | .inr z, t => .pure (gA g z, t)
theorem law_far (x : F.Code V.Call (Outer.Ans V.O.Ans) α) (t : τ) :
    lawWith (Hi g h) (x.via fun c => call (R := Far.Ans) (.inl c)) t = lawWith (H₀ h g) x t := by
  rw [lawWith_via]; simp only [lawWith_call]; rfl
theorem under_lift : under (Hi g h) (lift (hostS ν N key υ)) = GI ν N key υ h g := by
  funext c ⟨s, t⟩
  cases c
  · simp only [Common.under, lift, law_far, GI]
  · simp only [Common.under, lift, lawWith_map, lawWith_call, Hi, PMF.pure_map, GI]
theorem ideal_le (P) (u : σ) : mean (lawWith (HD (sh a κ₀) g (tables ν g)) (bodyD L ν N P) (∅, u)) (fun r => ind r.1) ≤
    mean (lawWith (Hi g (sh a κ)) (bodyI ν N P) (∅, u)) fun r => ind r.1 := by
  rw [mean_common, bodyI, mean_lawWith_sample_seq]
  refine mean_mono _ fun key _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_mono _ fun w _ => ?_
  rw [mean_lawWith_sample_seq]
  refine (mean_const (unif (F.Dg → F.Rounds)) _).symm.trans_le (mean_mono _ fun υ _ => ?_)
  have S : MoulinCores.Sim (RelI g) (under (HD (sh a κ₀) g (tables ν g)) (hostD L ν N key)) (under (GI ν N key υ (sh a κ) g) (hand L)) := by
    rintro x ⟨⟨s, k⟩, D, u⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, h, π, φ, ⟨⟩, f⟩
    rcases x with z | ⟨x, hx⟩
    · simp only [Common.under, hostD, hand, law_up, lawWith_map, hashed, lawWith_call, H₁, GI, hostS, H₀, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rel_same g h f u⟩
    · exact Coupled.map (agree ν N key υ a κ κ₀ g x hx u h f)
  have := S.run (P w) (s := (({ fixed := True }, fun _ => none), ∅, u)) (t := ((fun _ => none, 0, fun _ _ => none), { fixed := True }, ∅, u))
    ⟨rfl, rfl, ⟨fun j b => by rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;> exact (b rfl).elim, nofun⟩, fun _ => none, 0, rfl, nofun, fun _ _ b => (b rfl).elim⟩
    (fun r => won g key r.1 r.2.1.1.desk.book) (fun r => won g key r.1 r.2.2.1.desk.book) (fun _ => mean_le_one _ fun _ => ind_le_one _)
    fun r r' e => by obtain ⟨-, -, -, π, φ, b, -⟩ := e.2; rw [e.1, b]; rfl
  rw [one_mul, add_zero] at this
  refine this.trans_eq ?_
  rw [mean_lawWith_seq]
  refine Eq.symm (Eq.trans (mean_congr _ fun r _ => ?_) ((mean_lawWith_serve _ (lift (hostS ν N key υ)) _ _ _ fun r => won g key r.1.1 r.1.2.desk.book).trans ?_))
  · rw [law_far, law_last key g fun _ _ => rfl, mean_map]; rfl
  · rw [under_lift, mean_lawWith_map]
    exact mean_lawWith_serve (GI ν N key υ (sh a κ) g) (hand L) _ _ _ fun r => won g key r.1.1 r.2.1.desk.book
end Whole

end MoulinTables.Two.Run.Keying
