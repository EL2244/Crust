# Figures

Running [draw.py](draw.py) draws two versions of each figure, one for light pages and one for dark pages. Measured values are read from [bench/raw](../bench/raw/).

```
python3 -m venv $HOME/figures-env
. $HOME/figures-env/bin/activate
pip install -r requirements.txt
./draw.py
```

Figure text uses [Inter](https://rsms.me/inter/) 4.0 (Ubuntu 24.04 package `fonts-inter`) and falls back to DejaVu Sans when Inter is not installed.
