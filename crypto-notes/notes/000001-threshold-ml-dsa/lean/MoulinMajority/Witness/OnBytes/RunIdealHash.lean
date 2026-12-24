import MoulinMajority.Witness.Approvals.PassAll
import MoulinMajority.Witness.OnBytes.RunPlan
noncomputable section
namespace MoulinMajority.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Approvals MoulinMajority.Byte
variable (rid : Dig)

def mark (c : Fin 256) : Dig := update rid 0 (rid 0 + c)
def code (x : Bytes) : Fin 256 :=
  if h : ∃ d c, d.length = 64 ∧ x = encode [label "view", d, c] then h.choose.getD 0 0 - rid 0 + 1
  else if ∃ l, x = encode (label "rid" :: version :: [1] :: l) then 0 else if ∃ l, x = encode (label "rid" :: l) then 100
  else if ∃ l, x = encode (label "cohort" :: l) then 200 else if ∃ l, x = encode (label "image" :: l) then 201
  else if ∃ l, x = encode (label "key" :: l) then 202 else 203
def table (x : Bytes) : Dig := mark rid (code rid x)
variable {rid}
theorem mark_inj {c c'} (e : mark rid c = mark rid c') : c = c' := by simpa [mark] using congrFun e 0
theorem mark_zero : mark rid 0 = rid := by simp [mark]
theorem clean {l : List Bytes} {inp : Fin 256 → Bytes} (u : ∀ x ∈ l, x = inp (code rid x)) : ¬ Clash (table rid) l :=
  fun ⟨a, m, b, m', ne, e⟩ => ne ((u a m).trans ((mark_inj e).symm ▸ (u b m').symm))
theorem label_ne {w w' : String} {l l'} (e : encode (label w :: l) = encode (label w' :: l')) (u : label w ≠ label w' := by decide)
    (a : w.length < 100 := by decide) (b : w'.length < 100 := by decide) : False := u (encode_head (label_short a) (label_short b) e).1
theorem code_view (c : Fin 256) (y : Bytes) : code rid (encode [label "view", List.ofFn (mark rid c), y]) = c + 1 := by
  have h : ∃ d c', d.length = 64 ∧ encode [label "view", List.ofFn (mark rid c), y] = encode [label "view", d, c'] := ⟨_, _, by simp, rfl⟩
  obtain ⟨c', a, e⟩ := h.choose_spec
  rw [code, dif_pos h, ← (encode_head (by simp) (by omega) (encode_head label_short label_short e).2).1]
  simp [mark, List.ofFn_succ]
theorem code_key_rid (l) : code rid (encode (label "rid" :: version :: [1] :: l)) = 0 := by
  rw [code, dif_neg fun ⟨_, _, _, e⟩ => label_ne e, if_pos ⟨_, rfl⟩]
theorem code_batch_rid (l) : code rid (encode (label "rid" :: version :: [2] :: l)) = 100 := by
  rw [code, dif_neg fun ⟨_, _, _, e⟩ => label_ne e, if_neg, if_pos ⟨_, rfl⟩]
  rintro ⟨_, e⟩
  have := (encode_head (by decide) (by decide) (encode_head (by decide) (by decide) (encode_head label_short label_short e).2).2).1
  simp at this
theorem code_roster (l) : code rid (encode (label "cohort" :: l)) = 200 := by
  rw [code, dif_neg fun ⟨_, _, _, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_pos ⟨_, rfl⟩]
theorem code_image (l) : code rid (encode (label "image" :: l)) = 201 := by
  rw [code, dif_neg fun ⟨_, _, _, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e,
    if_neg fun ⟨_, e⟩ => label_ne e, if_pos ⟨_, rfl⟩]
theorem code_key (l) : code rid (encode (label "key" :: l)) = 202 := by
  rw [code, dif_neg fun ⟨_, _, _, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e,
    if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_pos ⟨_, rfl⟩]
theorem code_holds (l) : code rid (encode (label "holds" :: l)) = 203 := by
  rw [code, dif_neg fun ⟨_, _, _, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e,
    if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e]
theorem dg_mark {t ν B parts} {c : Fin 256} (e : ridOf ν (table rid) parts = List.ofFn (mark rid c)) (n : ℕ) :
    dgOf t ν B (table rid) parts n = List.ofFn (mark rid (c + .ofNat 256 n)) := by
  induction n with
  | zero => exact e.trans (by rw [show Fin.ofNat 256 0 = 0 from rfl, add_zero])
  | succ n ih =>
    rw [dgOf, ih, hashOf, table, code_view]; congr 2
    rw [add_assoc]; congr 1; ext; simp [Fin.val_add]

variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d : Hosts G} {z z' : St G}
theorem stored_key (ok : k.Ok) (r : Reach k o h (d, z)) (n : ¬ Clash h d.seen) {c τ a b y} (e : d.traces[c]? = some τ) (mk : τ.makes) (st : τ.stores)
    (m : Makes k o h (.reply c a b) z (some y) z') (grew : z.2.2.stored.length < z'.2.2.stored.length) :
    1 < y.length ∧ ∃ key, (pubs z'.2).take 1 = [(τ.party, key)] ∧ (τ.next h a b).r.rho = key.rho ∧ (τ.next h a b).r.t = key.t := by
  obtain ⟨I, hI, hs, hr⟩ := Wit.Pass.reached_more (o := o) (h := h) ok
  obtain ⟨i, g⟩ := hr _ r; obtain ⟨g, -⟩ := g n
  obtain ⟨-, -, -, -, ⟨u, -⟩ | ⟨l, l', x, y', hl, op, ct, e', -, -, -, -, -, tr, -, -, -, u⟩⟩ := hs _ _ _ _ i m
  · cases u
  cases e'
  have T := g.traces.2 c τ l e hl; have rd := (hI z i).links l (List.mem_of_getElem? hl)
  split_ifs at u with v
  swap; · have := congrArg List.length u; simp only [pubs, List.length_map] at this; omega
  obtain ⟨key, pb, ky⟩ := u
  obtain ⟨ρ, t⟩ := T.makes.1 mk
  have hm : G.committee l.party = ρ := by simpa [t, honest, Task.parties, Task.receivers, mem_on] using (Finset.mem_sdiff.1 rd.2.1).1
  have n' := T.count (t ▸ rfl) op
  have n26 : τ.n = 26 := by simpa [mk] using st.2
  have ky := keyed_make t ky
  refine ⟨v.2, key, by simp [pb, T.seat], ?_⟩
  simp only [Trace.next, mk, n26, true_and, if_true, fitted_eq t T.seat hm n' (tr (t ▸ rfl)) ct, show G.f (G.committee τ.party) = l.task.f by rw [t, T.seat, hm]; rfl]
  exact ⟨(T.rho mk op (by omega)).trans ky.1.symm, ky.2.symm⟩
end MoulinMajority.ByteMove.Run.Ideal
