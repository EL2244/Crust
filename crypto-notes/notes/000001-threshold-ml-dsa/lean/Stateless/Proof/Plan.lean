import Stateless.Statement
/-! # Theorem 1 from Lemma 5 and the game of listed values -/
namespace Stateless

theorem Sessions.unique_of (h5 : Sessions.ShowsListed) (h1 : Listed.Unique) : Sessions.Unique := by
  intro H expandA J N n L B hn hL
  have a := h5 H expandA J N n B hn
  have b := h1 H expandA J N L (Sessions.toListed H J B) hL
  linarith
end Stateless
