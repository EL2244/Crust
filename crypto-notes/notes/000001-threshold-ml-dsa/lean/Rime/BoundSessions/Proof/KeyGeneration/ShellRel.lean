import Rime.BoundSessions.Proof.KeyGeneration.ShellSpec
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit calls named)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} (g : (z : Ora T ⊕ Cell G) → Below T z)
omit g in
theorem joined_inj : ∀ {l l' : List Seed}, l.length = l'.length → l.flatMap B.bytes = l'.flatMap B.bytes → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h
  | a :: l, a' :: l', h, e => by
    simp only [List.flatMap_cons] at e
    obtain ⟨u, v⟩ := List.append_inj e (by simp [B.bytes])
    rw [List.ofFn_injective u, joined_inj (Nat.succ.inj h) v]
omit g in
theorem joined_length (l : List Seed) : (l.flatMap B.bytes).length = 48 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, B.bytes, List.length_ofFn]; omega
omit g in
theorem cut_ext {x y : Bytes} {a m : ℕ} (h : cutAt x a m = cutAt y a m) (k : ℕ) (lo : a ≤ k) (hi : k < a + m) :
    x.getD k 0 = y.getD k 0 := by
  have := congrFun h ⟨k - a, by omega⟩
  simpa only [cutAt, show a + (k - a) = k by omega] using this
omit g in
theorem bytes_ext {x y : Bytes} (l : x.length = y.length) (h : ∀ k < x.length, x.getD k 0 = y.getD k 0) : x = y :=
  List.ext_getElem l fun k a b => by simpa [List.getD_eq_getElem?_getD, a, b] using h k a
omit g in
theorem ofFour_inj {l l' : List Seed} (e : (Entry.ofFour l : Entry G) = .ofFour l') : l = l' := by
  have a := joined_length l; have b := joined_length l'
  unfold Entry.ofFour at e
  dsimp only at e
  by_cases c : l.length = 2
  · by_cases c' : l'.length = 2
    · rw [if_pos c, if_pos c'] at e
      simp only [Entry.one.injEq, FirstEntry.mk.injEq, and_true] at e
      refine joined_inj (c.trans c'.symm) (bytes_ext (by omega) fun k hk => ?_)
      by_cases q : k < 32
      exacts [cut_ext e.1 k (by omega) (by omega), cut_ext e.2 k (by omega) (by omega)]
    · rw [if_pos c, if_neg c'] at e; split_ifs at e
  by_cases c' : l'.length = 2
  · rw [if_neg c, if_pos c'] at e; split_ifs at e
  rw [if_neg c, if_neg c'] at e
  by_cases d : l.length = 4 ∧ G.pairs <;> by_cases d' : l'.length = 4 ∧ G.pairs
  · rw [if_pos d, if_pos d'] at e
    simp only [Entry.three.injEq, ThirdEntry.mk.injEq, List.cons.injEq, and_true] at e
    refine joined_inj (d.1.trans d'.1.symm) (bytes_ext (by omega) fun k hk => ?_)
    by_cases q : k < 64
    · exact cut_ext e.1 k (by omega) (by omega)
    by_cases q' : k < 128
    exacts [cut_ext e.2.1 k (by omega) (by omega), cut_ext e.2.2 k (by omega) (by omega)]
  · rw [if_pos d, if_neg d'] at e; cases e
  · rw [if_neg d, if_pos d'] at e; cases e
  · rw [if_neg d, if_neg d'] at e; exact Entry.four.inj e
def reads (i : Party G) (z : Ora T) : z.Ans := Hop.eval g (priv i z)
def at' (x : Point G) : x.Ans := g (.inl (.h x))
abbrev Kept (T : Signer G) := Now T × Seen (Below T)
def Logged (S : Kept T) (z : Ora T ⊕ Cell G) : Prop := ⟨z, g z⟩ ∈ S.2
def Noted {α : Type} (S : Kept T) (i : Party G) (p : Y T α) : Prop := ∀ z ∈ asked g (p.run.via (priv i)), watch z → Logged g S z
def Chain (S : Kept T) (p : Description G) (i : Party G) : Option (BoundSessions.Run G) → List (BoundSessions.Run G × Reply G × Message G × Dig) → Option (BoundSessions.Run G) → Prop
  | a, [], now => now = none ∨ now = a
  | a, x :: l, now => a = some x.1 ∧ Noted g S i (plan p i x.1 x.2.1) ∧ (Hop.eval (reads g i) (plan p i x.1 x.2.1).run).map (·.2) = some x.2.2.2 ∧
      ∃ b, Hop.eval (reads g i) (x.1.step p 0 i x.2.1).run = some (x.2.2.1, b) ∧ Chain S p i b l now
def Foreign (S : Kept T) (z : Root G) : Prop := Noted g S G.W.h (z.value (T := T)) ∧ ∀ p, z = .inl p → p ∈ S.1.1.away
def Origin (S : Kept T) (i : Party G) (y : Signed) : Prop :=
  (∃ q ∈ S.1.2.past, q.i = i ∧ ∃ σ rs x e m s d, (.one σ rs x, .one e, .two (m, s), d) ∈ q.steps ∧ ∃ p ∈ S.1.1.description,
    y = (context "round", (at' g (.round (Hop.eval (reads g i) (view (at' g (.description p)) 1 fun j => .one (e j)).run |>.getD 0) 2 (number i)
      (at' g (.entry (.two m))))).bytes)) ∨
  (∃ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q ∧ q.i = i ∧ ∃ gid V P b, Sealed S.1 m gid V P b ∧ y = (context "certify", (at' g (.certify gid (number i) b)).bytes)) ∨
  (∃ x : Away G, (∀ z ∈ x.root, Foreign g S z) ∧ Noted g S i (planAway (S.1.1.vk i) x) ∧
    ∃ c m rnd k, Hop.eval (reads g i) (planAway (S.1.1.vk i) x).run = some (.sign c m rnd k) ∧ y = (context c, m.bytes))
structure Inv (S : Kept T) : Prop where
  log : ∀ a ∈ S.2, a.2 = g a.1
  seed : S.1.1.seed = 0
  vk : ∀ i, S.1.1.vk i = if Honest i then some (G.W.identity.gen (g (.inr (.seed i .host)))).1 else none
  params : ∀ p ∈ S.1.1.description, p ∉ S.1.1.away ∧ ∀ i, Honest i → S.1.1.vk i = some (p.keys i)
  seats : S.1.2.past.map (·.i) = S.1.1.runs.map (·.1)
  caps : S.1.1.runs.length ≤ G.W.qRun ∧ S.1.1.runs.countP (·.1 = G.W.h) ≤ G.W.qG
  past : ∀ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q → Honest q.i ∧ ∃ p ∈ S.1.1.description, Logged g S (.inl (.h (.description p))) ∧
    (∃ r, q.sigma = g (.inr (.seed q.i (.run (at' g (.description p)) r)))) ∧ q.rs = at' g (.draw q.sigma (at' g (.description p)) .role) ∧
    q.one.nonce = at' g (.draw q.sigma (at' g (.description p)) .nonce) ∧
    q.one.coin = at' g (.coin (at' g (.description p)) q.i (at' g (.dealDraw q.rs .coin))) ∧
    Logged g S (.inl (.h (.coin (at' g (.description p)) q.i (at' g (.dealDraw q.rs .coin))))) ∧
    q.one.deals = ((above q.i).map fun j => at' g (.dealDigest (at' g (.description p)) q.i j ((sent q.i j).map fun C => at' g (.dealDraw q.rs (.seed C))))) ∧
    Chain g S p q.i (some (.one q.sigma q.rs q.one)) q.steps (S.1.1.runs[m]?.bind (·.2))
  signed : ∀ y ∈ S.1.2.signed, Origin g S y.1 y.2
  heard : ∀ q ∈ S.1.2.past, ∀ σ rs V e₁ x e y d, (.two σ rs V e₁ x, .two e, y, d) ∈ q.steps → ∀ j, Honest j → j ≠ q.i →
    (j, context "round", (at' g (.round V 2 (number j) (at' g (.entry (.two (e j).1))))).bytes) ∈ S.1.2.signed
structure Ext (S F : Kept T) : Prop where
  log : S.2 ⊆ F.2
  params : ∀ p ∈ S.1.1.description, F.1.1.description = some p
  away : S.1.1.away ⊆ F.1.1.away
  forged : S.1.2.forged.isSome → F.1.2.forged.isSome
  past : ∀ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q → ∃ q' : Past G, F.1.2.past[m]? = some q' ∧ q'.i = q.i ∧ q'.sigma = q.sigma ∧ q'.rs = q.rs ∧
    q'.one = q.one ∧ q.steps <+: q'.steps ∧ (S.1.1.runs[m]?.bind (·.2) = none → q'.steps = q.steps ∧ F.1.1.runs[m]?.bind (·.2) = none)
def Cert (r : ℕ) (F : Now T) (ms : Party G → ℕ) (gid : Dig) : Prop := mineOf r F = some (ms G.W.h) ∧
  ∀ j, Honest j → (F.2.past[ms j]?.map (·.i)) = some j ∧ ∃ V P b, Sealed F (ms j) gid V P b
def Fine (r : ℕ) (F : Kept T) : Prop := Apart mark F.2 ∧ F.1.2.forged = none ∧
  if r = G.W.qG then Twice F.1 else ¬ Twice F.1 ∧ ∃ ms gid, Cert r F.1 ms gid
def Dead (r : ℕ) (S : Kept T) : Prop := ∀ F, Ext S F → Inv g F → ¬ Fine r F
structure Data (G : Setting) where
  (e₁ : Party G → FirstEntry) (V₁ V₂ V₃ V₄ gid sid : Dig) (e₂ : Party G → SecondEntry G) (rho : Key) (e₃ : Party G → ThirdEntry G)
  (e₄ : Party G → List Seed) (P : Public G)
def Whole (F : Now T) (ms : Party G → ℕ) (D : Data G) : Prop := ∀ j, Honest j → ∃ q : Past G, F.2.past[ms j]? = some q ∧ q.i = j ∧
  q.one = D.e₁ j ∧ ∃ s₂ e₂ k parcels tr parcel k' got b x, (∀ a, (e₂ a).1 = D.e₂ a) ∧ q.steps = [
    (.one q.sigma q.rs q.one, .one D.e₁, .two (D.e₂ j, s₂), 0),
    (.two q.sigma q.rs D.V₁ D.e₁ (D.e₂ j, s₂), .two e₂, .three (D.e₃ j) parcels tr, 0),
    (.three q.sigma q.rs D.V₁ D.V₂ D.e₁ D.rho D.sid k (D.e₃ j), .three D.e₃ parcel, .four (D.e₄ j), 0),
    (.four q.sigma q.rs D.V₂ D.V₃ D.rho D.sid D.e₃ k' got (D.e₄ j), .four D.e₄, .certification D.V₄ D.P (b, x), D.gid)]
def left (x : Call T) (S : Kept T) : Low T (x.Reply × Kept T) :=
  if x.isOra then (fun r => (r.1, r.2, S.2)) <$> (serve x S.1).via signer
  else (fun r => (r.1.1, r.1.2, r.2)) <$> ((serve x S.1).via signer).serve (logger watch) S.2
def Keeps : Prop := ∀ G (T : Signer G) C' ld w g, Fit T C' ld w →
  (∀ y ∈ (fixed g ((opening T).serve (logger watch) [])).support, Inv g (y.1.2, y.2)) ∧
  (∀ x S, Inv g S → ∀ y ∈ (fixed g (left x S)).support, Inv g y.2 ∧ Ext S y.2) ∧
  (∀ S : Kept T, Ext S S) ∧ (∀ S S' F : Kept T, Ext S S' → Ext S' F → Ext S F) ∧
  ∀ (F : Kept T) r ms gid, Inv g F → Apart mark F.2 → Cert r F.1 ms gid → ∃ D, D.gid = gid ∧ Whole F.1 ms D
end Rime.BoundSessions.Keygen.Shell
