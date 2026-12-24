import MoulinUnaided.Proof.Whole.Channels.KeyPlan
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
variable {G : Moulin.Engine.Setup} {T : Kinds} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight}
  {z z' : B.sight.St} {v v' v'' : Vault G T}

theorem key_of_prefix (hp : v.keys <+: v'.keys) {h : ℕ} (hl : h < v.keys.length) : v'.key h = v.key h := by
  obtain ⟨l, e⟩ := hp
  simp only [Vault.key, ← e, List.getD_append _ _ _ _ hl]

def Watched : Input G T → Prop | .encryption .. | .pad _ | .share _ | .request .. => True | _ => False

theorem Ghost.Went.born_eq {a done} (h : g.Went z a done z') (hd : done ≠ .started) : g.born z' = g.born z :=
  funext fun c => (h.born c).elim id fun e => (hd e.1).elim
theorem Ghost.Went.rid_eq {a done} (h : g.Went z a done z')
    (hd : (∀ n d y, done ≠ .echo n d y) ∨ ∀ b ∈ a, ∀ r label, b.step ≠ .first r label) : g.rid z' = g.rid z :=
  funext fun c => (h.rid c).elim id fun ⟨b, hb, _, ⟨r, l, e⟩, n, d, y, e'⟩ =>
    hd.elim (fun hd => (hd n d y e').elim) fun hd => (hd b hb r l e).elim
theorem Ghost.Went.met_eq {a done} (h : g.Went z a done z') (ha : ∀ b ∈ a, ∀ d y, b.step ≠ .test (.inl .one) d y) :
    g.met z' = g.met z := funext fun c => propext
  ⟨fun hm => ((h.met c).2 hm).elim id fun ⟨b, hb, _, d, y, e⟩ => (ha b hb d y e).elim, (h.met c).1⟩
theorem Ghost.Went.passed_eq {a done} (h : g.Went z a done z') (hd : ∀ no, done ≠ .gated no) : g.passed z' = g.passed z :=
  funext fun r => propext ⟨fun hp => ((h.passed r).2 hp).elim id fun ⟨⟨no, e⟩, _⟩ => (hd no e).elim, (h.passed r).1⟩
theorem Ghost.Went.stored_eq {a done} (h : g.Went z a done z') (hd : ∀ n d, done ≠ .wave n d) : g.stored z' = g.stored z :=
  funext₂ fun n d => (h.stored n d).elim id fun e => (hd n d e.1).elim
theorem Ghost.Went.still {a} (h : g.Went z a .nothing z')
    (ha : ∀ b ∈ a, ∀ d y, b.step ≠ .test (.inl .one) d y) : g.Still z z' := by
  exact { h.toGrows with
    born := h.born_eq nofun, rid := h.rid_eq (.inl nofun), met := h.met_eq ha, passed := h.passed_eq nofun
    stored := h.stored_eq nofun }
end MoulinUnaided.Whole.Pairwise
